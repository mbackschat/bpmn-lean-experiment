import Kernel.Run
import Kernel.Laws.AdmissionRegistry
import Kernel.Laws.Step.Nested
import Kernel.Laws.Scopes
import Kernel.Laws.MultiInstance.Rules
import Kernel.Proofs.Step
import Kernel.Proofs.Step.Queue

/-! # Spike (K5b D2): `WellFormed.innerStarted` carried to Scopes' behave

Design D2 places `InnerStarted` beside `innerPlaced`: a queued begin's Event Sub-Process start reservation is of a start
Event under the begun element, and the begin names no reservation of its own. Its only setter is
`Feature.Subscriptions.fireEventStart` (`Proofs.Step.fired_begin`, the `insideBegin`/`closeBegin`/`reopenBegin` fills,
given `StartsUnder` from the applier's own `start?` and parent); Step's pop reads it off the queue (`BeginOrigin`),
`BodyPhases.begin` puts it on the inner tuple, and `HookContract.enterSubProcess`/`behaveSubProcess` carry it to Scopes.

This file proves what Scopes does with it:

* `innerStart?_startsUnder`: under admission's one-start-per-Sub-Process (`StartsSingle`, `start.subProcessCombination`),
  a start under the Event Sub-Process is the one `Feature.Scopes.innerStart?` chooses;
* `innerOfStart_of_ready`: the behave hook's tuple gives Q4's `InnerOfStart` (the reservation is of the chosen start);
* `behave_begin_placed`, `behave_nests`: Scopes' triggered-start begin is `BeginPlaced`, so its behave keeps `Nests`
  (Q4's gap at `behaveSubProcess_keeps`), from `IdsUnique` and `StartsSingle` (admission) and the tuple alone;
* the witness `espw` (a non-interrupting Event Sub-Process with one Timer start), opened by the registered start step,
  its start item fired through the producer's fill, and the field and Scopes' conclusion read at the queued begin;
* controls: a mutant start choice is refuted at the witness; a second start in the Event Sub-Process is refused by
  admission, breaks `StartsSingle`, and there the reservation and the chosen start differ. -/

namespace K5bD2

open Kernel Kernel.Step Kernel.Laws.State

/-! ## The admission fact Scopes reads -/

/-- Admission's `start.subProcessCombination` (`Admission.Flow.startCombination`): two starts declared under one parent
are one. A Bool-decidable form, read at a witness by `native_decide`, as `IdsUnique` is. -/
def StartsSingle (program : Program) : Prop :=
  ∀ a ∈ program.elements, ∀ b ∈ program.elements, (a.start?.bind (·.1.parent)).isSome = true →
    a.start?.bind (·.1.parent) = b.start?.bind (·.1.parent) → a.header.id = b.header.id

theorem orElse_none {α : Type} {a b : Option α} (none_ : (a <|> b) = none) : a = none ∧ b = none := by
  cases a with
  | none => exact ⟨rfl, none_⟩
  | some _ => cases none_

theorem two_le_of_mem {α : Type} {l : List α} {x y : α} (hx : x ∈ l) (hy : y ∈ l) (apart : x ≠ y) : 2 ≤ l.length := by
  rcases l with _ | ⟨z, _ | ⟨w, rest⟩⟩
  · cases hx
  · simp only [List.mem_singleton] at hx hy; exact absurd (hx.trans hy.symm) apart
  · simp

/-- An admitted program's start passed `start.subProcessCombination` (the `.elements` check, `AdmissionRegistry.element`
→ `kindChecks` → `Admission.Flow.startCombination`). -/
theorem startCombination_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none)
    {header : Header} {payload : StartPayload} (member : Element.start header payload ∈ program.elements) :
    Admission.Flow.startCombination program header = none := by
  have passed := Laws.AdmissionRegistry.findings_nil_of_admit admitted .elements (by simp [AdmissionRegistry.Check.sequence])
  simp only [AdmissionRegistry.Check.findings, AdmissionRegistry.located, List.filterMap_eq_nil_iff,
    Option.map_eq_none_iff] at passed
  have none_ := passed _ member
  unfold AdmissionRegistry.element at none_
  have kind := (orElse_none (orElse_none (orElse_none none_).2).2).1
  simp only [AdmissionRegistry.kindChecks] at kind
  exact (orElse_none (orElse_none kind).2).1

/-- **`StartsSingle` holds of every admitted program**: the choice-point premise is admission's, not assumed. -/
theorem startsSingle_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none) :
    StartsSingle program := by
  have canonical := Laws.AdmissionRegistry.canonical_of_admit admitted
  intro a aIn b bIn some_ same
  cases a with
  | start ha pa =>
    cases b with
    | start hb pb =>
      simp only [Element.start?, Option.bind_some] at some_ same
      obtain ⟨x, parentA⟩ := Option.isSome_iff_exists.mp some_
      have parentB : hb.parent = some x := same ▸ parentA
      show ha.id = hb.id
      refine Classical.byContradiction fun apart => ?_
      have refused := startCombination_of_admit admitted aIn
      simp only [Admission.Flow.startCombination, parentA, Option.isSome_some, ↓reduceIte] at refused
      have short : (Admission.Flow.siblingStarts program ha).length < 2 := by
        refine Nat.lt_of_not_le fun long => ?_
        simp only [ge_iff_le, long, ↓reduceIte] at refused
        cases refused
      have placeA : Admission.Flow.place program ha.id = some (some x, none) := by
        have found := canonical.element _ aIn
        simp only [Element.header] at found
        simp [Admission.Flow.place, found, Element.header, parentA]
      have placeB : Admission.Flow.place program hb.id = some (some x, none) := by
        have found := canonical.element _ bIn
        simp only [Element.header] at found
        simp [Admission.Flow.place, found, Element.header, parentB]
      have memA : (ha, pa) ∈ Admission.Flow.siblingStarts program ha :=
        List.mem_filterMap.mpr ⟨_, aIn, by simp [Element.start?, placeA]⟩
      have memB : (hb, pb) ∈ Admission.Flow.siblingStarts program ha :=
        List.mem_filterMap.mpr ⟨_, bIn, by simp [Element.start?, placeA, placeB]⟩
      exact absurd (two_le_of_mem memA memB fun same => apart (congrArg (·.1.id) same)) (by omega)
    | _ => simp_all [Element.start?]
  | _ => simp [Element.start?] at some_

/-- Under `StartsSingle`, a start declared under `scope` is the start `innerStart?` chooses there, whatever payload kind
it reads. -/
theorem innerStart?_startsUnder {ctx : Ctx} {scope start found : ElementId} {payload : ScopePayload}
    (single : StartsSingle ctx.program) (chosen : Feature.Scopes.innerStart? ctx scope payload = some start)
    (under : StartsUnder ctx.program found scope) : found = start := by
  unfold Feature.Scopes.innerStart? at chosen
  obtain ⟨⟨header, typed⟩, picked, rfl⟩ := Option.map_eq_some_iff.mp chosen
  have member : (header, typed) ∈ (ctx.program.children (some scope)).filterMap Element.start? := by
    split at picked <;> exact List.mem_of_find?_eq_some picked
  obtain ⟨child, inside, started⟩ := List.mem_filterMap.mp member
  have headed : child.header = header := Laws.Step.start?_header started
  have parent : child.header.parent = some scope := by
    unfold Program.children at inside
    have := (List.mem_filter.mp inside).2
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this.1
  have childUnder : child.start?.bind (·.1.parent) = some scope := by
    rw [started]; simp only [Option.bind_some]; rw [← headed, parent]
  obtain ⟨s, sIn, sId, sParent⟩ := under
  rw [← sId, ← headed]
  exact single s sIn child (Laws.IL.mem_children inside) (by rw [sParent]; rfl) (sParent.trans childUnder.symm)

/-! ## What Scopes needs, from the carried tuple -/

/-- Q4's restated premise (`spikes/k5b-q4/ScopesNested.lean`): the occurrence the entry's `inner` names is of the start
`innerStart?` chose. -/
def InnerOfStart (state : State) (inner : Option OccurrenceId) (start : ElementId) : Prop :=
  ∀ occurrence ∈ state.occurrences, inner = some occurrence.id → occurrence.element = start

/-- **The discharge**: the behave hook's tuple (`HookContract.behaveSubProcess` after D2) and `StartsSingle` give
`InnerOfStart`. No Subscriptions producer fact is read. -/
theorem innerOfStart_of_ready {ctx : Ctx} {state : State} {header : Header} {payload : ScopePayload}
    {occurrence : Occurrence} {entry : ScopeEntry} {scope : ScopeOccurrenceId} {start : ElementId}
    (single : StartsSingle ctx.program) (named : header.id = occurrence.element)
    (ready : ∀ id ∈ entry.inner.toList, Beginnable state scope id ∧ Unclaimed state id ∧
      ∀ found ∈ state.occurrences, found.id = id → found.scope = occurrence.scope ∧
        StartsUnder ctx.program found.element occurrence.element)
    (chosen : Feature.Scopes.innerStart? ctx header.id payload = some start) : InnerOfStart state entry.inner start := by
  intro found member held
  have under := ((ready found.id (by simp [held])).2.2 found member rfl).2
  rw [← named] at under
  exact innerStart?_startsUnder single chosen under

/-- Q4's `entered_placed`, copied: a child of the element a standing scope occurrence was entered for, begun there,
lies there, its reservation, if any, being of its element. -/
theorem entered_placed {program : Program} {state : State} {request : BeginRequest} {entry : ScopeOccurrence}
    {anchor : ElementId} (ids : Laws.MultiInstance.IdsUnique program) (formed : WellFormed program state)
    (member : entry ∈ state.scopes) (named : entry.id = request.scope) (element : entry.element = some anchor)
    (child : ∃ child ∈ program.children (some anchor), child.header.id = request.element)
    (reserved : ∀ occurrence ∈ state.occurrences, request.reserved = some occurrence.id → occurrence.element = request.element) :
    BeginPlaced program state request := by
  obtain ⟨found, inside, same⟩ := child
  have lookup : program.element? request.element = some found :=
    Laws.IL.element?_unique (Laws.IL.mem_children inside) same fun other otherIn otherNamed =>
      nodup_map_eq ids.headers otherIn (Laws.IL.mem_children inside) (otherNamed.trans same.symm)
  have parent : found.header.parent = some anchor := by
    unfold Program.children at inside
    have := (List.mem_filter.mp inside).2
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this.1
  refine ⟨fun holder held at_ => ?_, reserved⟩
  have same' : holder = entry := nodup_map_eq formed.distinct.scopes held member (at_.trans named.symm)
  subst same'
  exact .lies (.inside element (by rw [ilParent_of_element lookup, parent]))

/-- Scopes' triggered-start begin (`Feature.Scopes.behaveSubProcess`) is placed where it begins: the element half from
the entered scope occurrence (Q4), the reservation half from the carried tuple. -/
theorem behave_begin_placed {ctx : Ctx} {state : State} {header : Header} {payload : ScopePayload}
    {occurrence : Occurrence} {entry : ScopeEntry} {scope : ScopeOccurrenceId} {start : ElementId}
    (ids : Laws.MultiInstance.IdsUnique ctx.program) (single : StartsSingle ctx.program)
    (formed : WellFormed ctx.program state) (named : header.id = occurrence.element)
    (entered : ∃ opened ∈ state.scopes, opened.id = scope ∧ opened.occurrence = some occurrence.id ∧
      opened.element = some occurrence.element ∧ opened.parent = some occurrence.scope ∧ opened.calledInstance = none)
    (ready : ∀ id ∈ entry.inner.toList, Beginnable state scope id ∧ Unclaimed state id ∧
      ∀ found ∈ state.occurrences, found.id = id → found.scope = occurrence.scope ∧
        StartsUnder ctx.program found.element occurrence.element)
    (chosen : Feature.Scopes.innerStart? ctx header.id payload = some start) :
    BeginPlaced ctx.program state { element := start, scope, reserved := entry.inner } := by
  obtain ⟨opened, member, same, _, element_, _, _⟩ := entered
  rw [← named] at element_
  exact entered_placed ids formed member same element_ (Laws.Scopes.innerStart?_child chosen)
    (innerOfStart_of_ready single named ready chosen)

/-- **Scopes' behave keeps `Nests` at its triggered start** from `NestedInv`, the hook's own premises and the two
admission facts: the field Q4 found Scopes could not fill without a Subscriptions producer fact. -/
theorem behave_nests {ctx : Ctx} {state after : State} {header : Header} {payload : ScopePayload}
    {occurrence : Occurrence} {entry : ScopeEntry} {scope : ScopeOccurrenceId} {start : ElementId}
    (ids : Laws.MultiInstance.IdsUnique ctx.program) (single : StartsSingle ctx.program)
    (holds : Laws.Step.NestedInv ctx.program state) (named : header.id = occurrence.element)
    (entered : ∃ opened ∈ state.scopes, opened.id = scope ∧ opened.occurrence = some occurrence.id ∧
      opened.element = some occurrence.element ∧ opened.parent = some occurrence.scope ∧ opened.calledInstance = none)
    (ready : ∀ id ∈ entry.inner.toList, Beginnable state scope id ∧ Unclaimed state id ∧
      ∀ found ∈ state.occurrences, found.id = id → found.scope = occurrence.scope ∧
        StartsUnder ctx.program found.element occurrence.element)
    (chosen : Feature.Scopes.innerStart? ctx header.id payload = some start)
    (ran : Feature.Scopes.behaveSubProcess ctx header payload entry scope state = .ok after) : Nests ctx.program after := by
  unfold Feature.Scopes.behaveSubProcess at ran
  simp only [chosen] at ran
  cases ran
  exact signal_nests holds.2 (fun _ same => by
      cases same; exact behave_begin_placed ids single holds.1 named entered ready chosen)
    fun _ _ _ _ _ _ same => by cases same

/-- `behave_nests` with the choice-point premise discharged by admission: only `IdsUnique` (the IL identifier contract
the kernel's proofs already take) stays a hypothesis. -/
theorem behave_nests_of_admit {ctx : Ctx} {state after : State} {header : Header} {payload : ScopePayload}
    {occurrence : Occurrence} {entry : ScopeEntry} {scope : ScopeOccurrenceId} {start : ElementId}
    (ids : Laws.MultiInstance.IdsUnique ctx.program) (admitted : AdmissionRegistry.admit ctx.program = none)
    (holds : Laws.Step.NestedInv ctx.program state) (named : header.id = occurrence.element)
    (entered : ∃ opened ∈ state.scopes, opened.id = scope ∧ opened.occurrence = some occurrence.id ∧
      opened.element = some occurrence.element ∧ opened.parent = some occurrence.scope ∧ opened.calledInstance = none)
    (ready : ∀ id ∈ entry.inner.toList, Beginnable state scope id ∧ Unclaimed state id ∧
      ∀ found ∈ state.occurrences, found.id = id → found.scope = occurrence.scope ∧
        StartsUnder ctx.program found.element occurrence.element)
    (chosen : Feature.Scopes.innerStart? ctx header.id payload = some start)
    (ran : Feature.Scopes.behaveSubProcess ctx header payload entry scope state = .ok after) : Nests ctx.program after :=
  behave_nests ids (startsSingle_of_admit admitted) holds named entered ready chosen ran

/-! ## The witness, opened by the registered steps -/

def read (text : String) (stimuli : String) : Except String (Program × Input × Input) := do
  let p ← Codec.programFromJson (← Codec.parseStrict text)
  let [(_, i0, _), (_, i1, _)] ← Run.stimuliFromJson (← Codec.parseStrict stimuli) | .error "inputs"
  pure (p, i0, i1)

def stimuliW : String :=
  "{\"stimuli\":[{\"kind\":\"start\",\"instanceId\":\"I\",\"variables\":[],\"commandId\":\"s0\"}," ++
  "{\"kind\":\"timerFire\",\"commandId\":\"t1\",\"logicalTimeMs\":1000,\"occurrence\":{\"processInstanceId\":\"I\",\"elementId\":\"ES\",\"activation\":1}}]}"

def triple : Program × Input × Input := (read (include_str "fixtures/espw.program.json") stimuliW).toOption.get (by native_decide)
def p : Program := triple.1
def start : Input := triple.2.1
def fire : Input := triple.2.2
def s1 : State := (Step.step Registry.hooks p none start).toOption.get (by native_decide)
def s2 : State := (Step.step Registry.hooks p (some s1) fire).toOption.get (by native_decide)

theorem toOption_ok {ε α : Type} {x : Except ε α} {a : α} (h : x.toOption = some a) : x = .ok a := by
  cases x with
  | ok v => simp [Except.toOption] at h; rw [h]
  | error e => simp [Except.toOption] at h

/-- The registered start step commits `s1`; the registered Timer firing commits `s2` from it. -/
theorem ran1 : Step.step Registry.hooks p none start = .ok s1 := toOption_ok (Option.some_get _).symm
theorem ran2 : Step.step Registry.hooks p (some s1) fire = .ok s2 := toOption_ok (Option.some_get _).symm

theorem admitted : AdmissionRegistry.admit p = none := by native_decide
theorem single : StartsSingle p := startsSingle_of_admit admitted
/-- Cross-check of the admission lemma by evaluation. -/
theorem single' : StartsSingle p := by unfold StartsSingle; native_decide

def es : ElementId := ⟨"ES"⟩
def esp : ElementId := ⟨"ESP"⟩
def ew : ElementId := ⟨"EW"⟩

/-- The firing ran the Event Sub-Process path: `s2` holds the Event Sub-Process's occurrence and, in its scope
occurrence, the Task its start leads to. -/
theorem observed2 : (s2.occurrences.any (·.element == esp) && s2.occurrences.any fun o => o.element == ew &&
    s2.scopes.any fun x => x.id == o.scope && x.element == some esp) = true := by native_decide

theorem atRest1 : Laws.Step.AtRest Registry.hooks p s1 := Kernel.Proofs.Step.registered_startIs p start s1 ran1
/-- The D2-carrying contract composes over this very run: `WellFormed`, `innerStarted` included, after the firing. -/
theorem atRest2 : Laws.Step.AtRest Registry.hooks p s2 := Kernel.Proofs.Step.registered_stepKeeps p fire s1 s2 atRest1 ran2

/-- The start's open item at `s1`, whose firing queues the Event Sub-Process's begin. -/
def it : OpenItem := ((itemList s1.openItems).find? (·.element == es)).get (by native_decide)
theorem it_found : (itemList s1.openItems).find? (·.element == es) = some it := (Option.some_get _).symm
theorem it_member : it ∈ itemList s1.openItems := List.mem_of_find?_eq_some it_found
theorem it_site : it.site = .start := by
  have h : (match it.site with | .start => true | _ => false) = true := by native_decide
  split at h
  · assumption
  · cases h
theorem it_start : ((p.element? it.element).bind (·.start?)).isSome = true := by native_decide
theorem it_under : StartsUnder p it.element esp := by unfold StartsUnder; native_decide

/-- The begin `fireEventStart` queues for a non-interrupting, non-cycle Timer start (`afterFiring`, `closeBegin`). -/
def request : BeginRequest := { element := esp, scope := it.scope, writes := [], inner := some it.id.occurrence, locals := [] }
def q : State := (s1.closeItem it.id).signal (.begin request)

/-- **The producer, applied**: the `closeBegin` fill (`Proofs.Step.fired_begin`) keeps `WellFormed` at `q`. -/
theorem formed_q : WellFormed p q :=
  have ⟨closed, fired⟩ := closeItem_fired atRest1.formed it_member
  Kernel.Proofs.Step.fired_begin closed fired it_site it_start esp [] (locals := []) it_under

theorem queued_q : Queued q request := .inl (by
  show Signal.begin request ∈ allSignals ((s1.closeItem it.id).signal (.begin request))
  rw [signal_eq, allSignals_append]; exact List.mem_append_right _ (List.mem_singleton_self _))

/-- The reservation's occurrence stands at `q`, so the field is read at a standing occurrence, not vacuously. -/
def reservation : Occurrence := (q.occurrences.find? (·.id == it.id.occurrence)).get (by native_decide)
theorem reservation_found : q.occurrences.find? (·.id == it.id.occurrence) = some reservation := (Option.some_get _).symm
theorem reservation_member : reservation ∈ q.occurrences := List.mem_of_find?_eq_some reservation_found
theorem reservation_id : reservation.id = it.id.occurrence := by
  have := List.find?_some reservation_found; simpa using this

/-- **The field at the queued begin**: the reservation is of a start under the Event Sub-Process, and the begin names
no reservation of its own. -/
theorem field_q : request.reserved = none ∧ StartsUnder p reservation.element esp :=
  formed_q.innerStarted request queued_q it.id.occurrence (by simp [request]) reservation reservation_member reservation_id

/-- **Scopes' conclusion at the witness**: whatever start `innerStart?` chooses inside the Event Sub-Process, the
reservation the begin carries is of it. -/
theorem innerOf_q {ctx : Ctx} {payload : ScopePayload} {chosen : ElementId} (same : ctx.program = p)
    (picked : Feature.Scopes.innerStart? ctx esp payload = some chosen) : reservation.element = chosen := by
  have under : StartsUnder ctx.program reservation.element esp := same ▸ field_q.2
  exact innerStart?_startsUnder (same ▸ single) picked under

theorem reservation_es : reservation.element = es := by native_decide

/-! ## Controls -/

/-- A mutant start choice (the Event Sub-Process's Task) is refuted at the witness: the reservation is not of it. -/
theorem mutant_choice : ¬ InnerOfStart q request.inner ew := fun holds => by
  have := holds reservation reservation_member (by simp [request, reservation_id])
  rw [reservation_es] at this
  exact absurd this (by native_decide)

def stimuliNeg : String :=
  "{\"stimuli\":[{\"kind\":\"start\",\"instanceId\":\"I\",\"variables\":[],\"commandId\":\"s0\"}," ++
  "{\"kind\":\"timerFire\",\"commandId\":\"t1\",\"logicalTimeMs\":1000,\"occurrence\":{\"processInstanceId\":\"I\",\"elementId\":\"ES0\",\"activation\":1}}]}"

/-- `espneg`: a None start `ES0` declared before the Timer start `ES` in the Event Sub-Process. -/
def tripleNeg : Program × Input × Input :=
  (read (include_str "fixtures/espneg.program.json") stimuliNeg).toOption.get (by native_decide)
def pneg : Program := tripleNeg.1
/-- `espneg2`: a second Timer start `ES0` after `ES`. -/
def pneg2 : Program := ((read (include_str "fixtures/espneg2.program.json") stimuliW).toOption.get (by native_decide)).1

theorem neg_refused : AdmissionRegistry.admit pneg = some "start.subProcessCombination" := by native_decide
theorem neg2_refused : AdmissionRegistry.admit pneg2 = some "start.subProcessCombination" := by native_decide
theorem neg_unsingle : ¬ StartsSingle pneg := by unfold StartsSingle; native_decide
theorem neg2_unsingle : ¬ StartsSingle pneg2 := by unfold StartsSingle; native_decide

def es0 : ElementId := ⟨"ES0"⟩
def sneg : State := (Step.step Registry.hooks pneg none tripleNeg.2.1).toOption.get (by native_decide)

/-- Under the refused `espneg`, the start item the step opens is `ES0`'s (`startEvent?` takes the first start), and
both `ES0` and `ES` are starts under the Event Sub-Process: the WellFormed field would hold for either, so without
`StartsSingle` it cannot tell the reservation's start from the one `innerStart?` chooses (`ES`, the first with a
subscription). -/
theorem neg_divergent : ((itemList sneg.openItems).any (·.element == es0)) = true ∧
    ¬ ((itemList sneg.openItems).any (·.element == es)) = true ∧
    StartsUnder pneg es0 esp ∧ StartsUnder pneg es esp ∧ es0 ≠ es := by
  refine ⟨by native_decide, by native_decide, by unfold StartsUnder; native_decide, by unfold StartsUnder; native_decide,
    by native_decide⟩

end K5bD2

#print axioms K5bD2.startsSingle_of_admit
#print axioms K5bD2.innerStart?_startsUnder
#print axioms K5bD2.innerOfStart_of_ready
#print axioms K5bD2.behave_begin_placed
#print axioms K5bD2.behave_nests
#print axioms K5bD2.behave_nests_of_admit
#print axioms K5bD2.atRest2
#print axioms K5bD2.observed2
#print axioms K5bD2.formed_q
#print axioms K5bD2.field_q
#print axioms K5bD2.innerOf_q
#print axioms K5bD2.mutant_choice
#print axioms K5bD2.neg_refused
#print axioms K5bD2.neg2_refused
#print axioms K5bD2.neg_unsingle
#print axioms K5bD2.neg2_unsingle
#print axioms K5bD2.neg_divergent
