module

public import Kernel.Laws.State.Frames

/-! # Where a queued trigger comes from

What a step's hooks are handed about the trigger a queued compensation or Cancel raise names, stated over the fields
alone so that `Kernel.Laws.Step.HookContract`, the features' records and the frames of the proof lanes read one
vocabulary: the occurrence a throw raises or compensates from was begun from a state that kept the invariant
(`BegunFrom`, `RaisesFrom`), a raise or compensation `Step` runs was taken off the head of a queue that kept it
(`Popped`), and a caught Cancel's compensation takes the trigger of the raise it was taken off (`RollsBack`), through
search steps that move no trigger (`Steady`). Nothing executable
imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

/-- `signal` queues no compensation and no Cancel raise, so it carries no trigger. -/
def Untriggered (signal : Signal) : Prop :=
  (∀ scope activity trigger leave resume, signal ≠ .compensate scope activity trigger leave resume) ∧
    ∀ event origin, signal = .raise event origin → event.isCancel = false

/-- What a raise's search steps keep of what it reads: the occurrences, the scope occurrences, their process instances,
the activation counters and the queued begins, with no identity issued back, no compensation run added and only
signals queued that carry no trigger (`Untriggered`). -/
structure Steady (before after : State) : Prop where
  occurrences : after.occurrences = before.occurrences
  scopes : after.scopes = before.scopes
  issued : OccurrenceGrows before after
  ordinals : after.scopeOrdinals = before.scopeOrdinals
  queued : ∀ request, Queued after request → Queued before request
  instances : ∀ scope, after.instanceOf scope = before.instanceOf scope
  activations : after.activations = before.activations
  runs : ∀ run ∈ after.slots.compensation.runs, run ∈ before.slots.compensation.runs
  signals : ∃ more, allSignals after = allSignals before ++ more ∧ ∀ signal ∈ more, Untriggered signal
  table : TableGrows before after

theorem Steady.refl (state : State) : Steady state state :=
  ⟨rfl, rfl, .refl _, rfl, fun _ => id, fun _ => rfl, rfl, fun _ => id, ⟨[], by simp only [List.append_nil], by simp only [List.not_mem_nil, false_implies, implies_true]⟩, .refl _⟩

theorem Steady.trans {first second third : State} (one : Steady first second) (two : Steady second third) :
    Steady first third := by
  obtain ⟨more, appended, quiet⟩ := one.signals
  obtain ⟨further, appendedTwo, quietTwo⟩ := two.signals
  refine ⟨two.occurrences.trans one.occurrences, two.scopes.trans one.scopes, one.issued.trans two.issued,
    two.ordinals.trans one.ordinals,
    fun request queued => one.queued request (two.queued request queued), fun scope => (two.instances scope).trans
      (one.instances scope), two.activations.trans one.activations, fun run inside => one.runs run (two.runs run inside),
    ⟨more ++ further, by rw [appendedTwo, appended, List.append_assoc], fun signal inside => ?_⟩, one.table.trans two.table⟩
  rcases List.mem_append.mp inside with early | late
  · exact quiet signal early
  · exact quietTwo signal late

/-- A `Steady` step keeps every scope-key history: it keeps the scope occurrences and their counters. -/
theorem Steady.grows {before after : State} (steady : Steady before after) : ScopeGrows before after :=
  .of_same (congrArg (List.map (·.id)) steady.scopes) steady.ordinals steady.table

/-- What `Step.begin` establishes of the request it begins from `before`, for the throw its occurrence of the element
role makes (`Step.roleOf`, `Laws.Step.HookContract.arriveThrow`): the request's scope occurrence stands and the
reservation it names, if any, is beginnable there, so the begun occurrence is that unbegun reservation or a fresh issue
under the element's own counter. -/
structure BeginsThrow (before : State) (request : BeginRequest) (occurrence : Occurrence) : Prop where
  scope : request.scope ∈ scopeIds before
  reserved : ∀ id, request.reserved = some id → Startable before request.scope id
  role : occurrence.role = .element

/-- `occurrence` is the one a begin from a state that kept `inv` began, leaving `state`, for a throw (`BeginsThrow`). -/
def BegunAt (inv : State → Prop) (state : State) (occurrence : Occurrence) : Prop :=
  ∃ before request role sourceType, inv before ∧ BeginsThrow before request occurrence ∧
    before.beginOccurrence request role sourceType = (state, occurrence)

/-- What a begin's stages before its behaviour keep of what a throw's trigger reads: the standing scope occurrences and
their process instances, the feature slots, and the queued triggers, every signal they queue carrying none
(`Untriggered`). A scope occurrence they enter, the begun occurrence's frame (R-49), was never issued before. -/
structure StagesKept (before after : State) : Prop where
  stand : ∀ x ∈ scopeIds before, x ∈ scopeIds after
  scopes : ∀ x ∈ scopeIds after, x ∈ scopeIds before ∨ ¬ ScopeIssued before x
  grows : ScopeGrows before after
  instances : ∀ x ∈ scopeIds before, after.instanceOf x = before.instanceOf x
  slots : after.slots = before.slots
  signals : ∀ signal ∈ allSignals after, signal ∈ allSignals before ∨ Untriggered signal

/-- Stages that enter no scope occurrence. -/
theorem StagesKept.of_scopes {before after : State} (scopes : after.scopes = before.scopes) (grows : ScopeGrows before after)
    (instances : ∀ x, after.instanceOf x = before.instanceOf x) (slots : after.slots = before.slots)
    (signals : ∀ signal ∈ allSignals after, signal ∈ allSignals before ∨ Untriggered signal) : StagesKept before after :=
  have same : scopeIds after = scopeIds before := by simp only [scopeIds, scopes]
  ⟨fun _ inside => same ▸ inside, fun _ inside => .inl (same ▸ inside), grows, fun x _ => instances x, slots, signals⟩

theorem StagesKept.refl (state : State) : StagesKept state state :=
  .of_scopes rfl (.refl _) (fun _ => rfl) rfl fun _ inside => .inl inside

theorem StagesKept.trans {a b c : State} (one : StagesKept a b) (two : StagesKept b c) : StagesKept a c :=
  ⟨fun x inside => two.stand x (one.stand x inside),
    fun x inside => (two.scopes x inside).elim (one.scopes x) fun fresh => .inr fun issued => fresh (one.grows.issued issued),
    one.grows.trans two.grows,
    fun x inside => (two.instances x (one.stand x inside)).trans (one.instances x inside), two.slots.trans one.slots,
    fun signal inside => (two.signals signal inside).elim (one.signals signal) .inr⟩

/-- What an expression evaluated from any scope occurrence and an occurrence's own frame read (`State.evalContext`,
`State.ownScope`) is the same in `after` as in `before`: the variable sets, the scope occurrences, the owner index and
the logical time. A begin's stages between its entry and its behaviour keep it where no start listener runs
(`Laws.Step.HookContract.openBegun`, `openTimers`, `evaluateBegun`), so a behaviour reads what its entry read. -/
structure ReadsKept (before after : State) : Prop where
  variables : after.variables = before.variables
  scopeMap : after.scopeMap = before.scopeMap
  owners : after.owners = before.owners
  logicalTimeMs : after.logicalTimeMs = before.logicalTimeMs

theorem ReadsKept.refl (state : State) : ReadsKept state state := ⟨rfl, rfl, rfl, rfl⟩

theorem ReadsKept.trans {a b c : State} (one : ReadsKept a b) (two : ReadsKept b c) : ReadsKept a c :=
  ⟨two.variables.trans one.variables, two.scopeMap.trans one.scopeMap, two.owners.trans one.owners,
    two.logicalTimeMs.trans one.logicalTimeMs⟩

/-- `state` is what a begin's stages left of the state a begin began `occurrence` in (`BegunAt`), which stands. -/
def BegunFrom (inv : State → Prop) (state : State) (occurrence : Occurrence) : Prop :=
  ∃ base, BegunAt inv base occurrence ∧ StagesKept base state ∧ occurrence ∈ state.occurrences

theorem BegunFrom.stages {inv : State → Prop} {state after : State} {occurrence : Occurrence}
    (begun : BegunFrom inv state occurrence) (kept : StagesKept state after)
    (stands : occurrence ∈ after.occurrences) : BegunFrom inv after occurrence :=
  have ⟨base, at_, ⟨before, _⟩⟩ := begun
  ⟨base, at_, before.trans kept, stands⟩

/-- `state` is where a throw raises from: the state a begin of `occurrence` from a state that kept `inv` left, or that
state with the occurrence's completion queued. -/
def RaisesFrom (inv : State → Prop) (occurrence : Occurrence) (state : State) : Prop :=
  ∃ base, BegunFrom inv base occurrence ∧ (state = base ∨ ∃ leave, state = base.signal (.complete occurrence.id leave (.values []) .outward))

/-- `state` is what taking `signal`, queued under `unit`, off a queue that kept `inv` left. -/
def Popped (inv : State → Prop) (signal : Signal) (state : State) : Prop :=
  ∃ queue unit, inv queue ∧ queue.queuedSignals[unit]? = some signal ∧
    state = { queue with queuedSignals := queue.queuedSignals.erase unit }

/-- `trigger` is the thrower of a Cancel raise taken off a queue that kept `inv` (`Popped`), whose search reached
`state`, or `state` with a host disarmed, by `Steady` steps: the trigger a caught Cancel's compensation takes
(`Feature.Propagation.leaveOccurrence`). The raise's scope occurrence stood when it was taken off, since a search from
a scope occurrence that is gone fails (`Feature.Propagation.searchScopes`, #121). -/
def RollsBack (inv : State → Prop) (trigger : OccurrenceName) (state : State) : Prop :=
  ∃ base raised origin searched, Popped inv (.raise raised origin) base ∧ origin.scope ∈ scopeIds base ∧
    raised.isCancel = true ∧
    Steady base searched ∧ (state = searched ∨ ∃ host, state = searched.disarm host) ∧
    trigger = { processInstanceId := searched.instanceOf origin.scope, element := origin.element,
                activation := origin.activation, role := origin.role }

section Weaken

variable {inv weaker : State → Prop} (weakens : ∀ t, inv t → weaker t)
include weakens

theorem BegunFrom.imp {state : State} {occurrence : Occurrence} (begun : BegunFrom inv state occurrence) :
    BegunFrom weaker state occurrence := by
  obtain ⟨base, ⟨before, request, rest⟩, kept⟩ := begun
  obtain ⟨role, sourceType, holds, made⟩ := rest
  exact ⟨base, ⟨before, request, role, sourceType, weakens _ holds, made⟩, kept⟩

theorem RaisesFrom.imp {occurrence : Occurrence} {state : State} (raises : RaisesFrom inv occurrence state) :
    RaisesFrom weaker occurrence state := by
  obtain ⟨base, begun, at_⟩ := raises
  exact ⟨base, begun.imp weakens, at_⟩

theorem Popped.imp {signal : Signal} {state : State} (popped : Popped inv signal state) : Popped weaker signal state := by
  obtain ⟨queue, unit, holds, rest₁⟩ := popped
  obtain ⟨found, same⟩ := rest₁
  exact ⟨queue, unit, weakens _ holds, found, same⟩

theorem RollsBack.imp {trigger : OccurrenceName} {state : State} (rolls : RollsBack inv trigger state) :
    RollsBack weaker trigger state := by
  obtain ⟨base, raised, origin, rest⟩ := rolls
  obtain ⟨searched, popped, rest⟩ := rest
  exact ⟨base, raised, origin, searched, popped.imp weakens, rest⟩

end Weaken

end Kernel.Laws.State
