module

public import Kernel.Laws.Population.Timers
public import Kernel.Laws.Population.Deploy
public import Kernel.Laws.Population.InstanceNames
import Kernel.Laws.State
import Kernel.Laws.State.Criteria
import all Kernel.Population
import all Kernel.Population.Contract
import all Kernel.Population.Signals
import all Kernel.Population.Messages
import all Kernel.Population.Timers
import all Kernel.Population.Conditions

/-! # Laws of the population

The obligations of the [population semantics](../../docs/kernel/semantics/POPULATION-SEMANTICS-SPEC.md) over its
result types, independent of the mechanisms that produce them: the command ledger binds each command identity once and
that first binding survives every replay, commands are numbered from 1, a fan-out spends at most its receiver budget,
receivers follow the explicit order or the linearization, every started instance carries an identity its command
derives, and two starts share one only by one spelled text or by a collision of SHA-256; over the fan-out machine, each snapshot is taken when its intent is reached and each committed receiver's
intents go first. `Kernel.Laws.Population.Timers` holds the Timer-start laws. The receiver budget is a parameter; the
proof wave instantiates it with `cascadeBound` when it proves `Population.apply` against these laws.

A law names a public function of this family only where the specification spells out that function's output format, as
the derived instance identities `startedInstanceId`, `cascadeInstanceId` and `timerInstanceId`; never an evaluator
([module table](../../docs/kernel/ARCHITECTURE-SPEC.md#modules-and-build-shape)).

Each law is followed by its non-vacuity witness: values that satisfy it and, where the law could otherwise hold of
everything, values that violate it. The witnesses read only the laws, never a population mechanism's body.

The lemmas about the mechanisms' bodies are five. `linearizeReceivers_linearized` is that the kernel lists a snapshot
in the defined linearization, which `Linearized.unique` makes the only one. `runStimuli_held` is that a run reaches its instances only through
`Step.step` of their deployments' programs, so whatever `Step.step` keeps of an instance every instance it holds keeps
(`StepsKeep`); `Kernel.Proofs.State` instantiates it with `Laws.State.WellFormed`. `timerStartCheck_agrees` is that a
Timer start check reads of the compact registry only its deployment's key's current entry, so a host that keeps the
registry by key answers it from that key's record (`Kernel.Laws.Population.Deploy.Agrees`). `publicationCriteriaRefusal_of`
is that a publication's criteria are refused over the compact registry as over every registered deployment, and
`messageStartCandidates_described` that a name reaches no start of a deployment whose names do not address, so its
reading may be left out there.
-/

@[expose] public section

namespace Kernel.Laws.Population

open Kernel Kernel.Population

/-! ## The command ledger -/

/-- The ledger keys each command identity once. -/
def LedgerKeyed (ledger : List LedgerEntry) : Prop :=
  (ledger.map (·.commandId)).Nodup

/-- Every binding the ledger held before is held after: a command's first binding survives. -/
def BindingsSurvive (before after : List LedgerEntry) : Prop :=
  ∀ entry ∈ before, entry ∈ after

/-- Commands are numbered in arrival order from 1; an instance input takes no ordinal. -/
def Numbered (steps : List StepResult) : Prop :=
  ∀ (index : Nat) (bound : index < steps.length), steps[index].ordinal = index + 1

/-- What a repeated command answers: the recorded resolution for equal content, else `command-content-mismatch`; the
digest is of the content without its logical time, since a retry arrives later. -/
def ReplayAnswers (entry : LedgerEntry) (digest : String) (resolution : Resolution) : Prop :=
  entry.digest = digest ∧ resolution = entry.result.resolution ∨
    entry.digest ≠ digest ∧ resolution = .rejected "command-content-mismatch"

/-- A command whose identity the ledger holds as `entry` answers under its own ordinal and time and changes nothing
else: no rematch and no second start (engine contract point 5). -/
structure Replays (before after : Progress) (entry : LedgerEntry) (digest : String) (atMs : Nat) : Prop where
  answer : ∃ resolution, ReplayAnswers entry digest resolution ∧
    after.steps = before.steps ++ [{ commandId := entry.commandId, ordinal := before.steps.length + 1, atMs, resolution }]
  registry : after.registry = before.registry
  deployments : after.deployments = before.deployments
  instances : after.instances = before.instances
  ledger : after.ledger = before.ledger
  occurrences : after.occurrences = before.occurrences
  inputFailures : after.inputFailures = before.inputFailures
  inputCascades : after.inputCascades = before.inputCascades

/-- A command whose identity the ledger does not hold is answered once and its answer bound under its digest. -/
structure Binds (before after : Progress) (commandId digest : String) (atMs : Nat) : Prop where
  fresh : commandId ∉ before.ledger.map (·.commandId)
  answer : ∃ resolution,
    let result : StepResult := { commandId, ordinal := before.steps.length + 1, atMs, resolution }
    after.steps = before.steps ++ [result] ∧ after.ledger = before.ledger ++ [({ commandId, digest, result } : LedgerEntry)]

theorem Replays.survive {before after : Progress} {entry : LedgerEntry} {digest : String} {atMs : Nat}
    (replays : Replays before after entry digest atMs) : BindingsSurvive before.ledger after.ledger := by
  intro kept member
  rw [replays.ledger]
  exact member

theorem Binds.survive {before after : Progress} {commandId digest : String} {atMs : Nat}
    (binds : Binds before after commandId digest atMs) : BindingsSurvive before.ledger after.ledger := by
  intro kept member
  obtain ⟨_, _, ledger⟩ := binds.answer
  rw [ledger]
  exact List.mem_append_left _ member

theorem Binds.keyed {before after : Progress} {commandId digest : String} {atMs : Nat}
    (binds : Binds before after commandId digest atMs) (keyed : LedgerKeyed before.ledger) :
    LedgerKeyed after.ledger := by
  obtain ⟨_, _, ledger⟩ := binds.answer
  unfold LedgerKeyed at keyed ⊢
  rw [ledger, List.map_append, List.nodup_append]
  refine ⟨keyed, by simp, fun held member added single same => binds.fresh ?_⟩
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at single
  exact single ▸ same ▸ member

theorem Replays.numbered {before after : Progress} {entry : LedgerEntry} {digest : String} {atMs : Nat}
    (replays : Replays before after entry digest atMs) (numbered : Numbered before.steps) : Numbered after.steps := by
  obtain ⟨_, _, steps⟩ := replays.answer
  intro index bound
  simp only [steps, List.length_append, List.length_singleton] at bound ⊢
  rcases Nat.lt_or_ge index before.steps.length with earlier | last
  · rw [List.getElem_append_left earlier]
    exact numbered index earlier
  · have : index = before.steps.length := by omega
    subst this
    simp

/-! ## Fan-out budget -/

/-- The entry that ends a fan-out past its receiver budget. -/
def BoundStop (entry : FanOutEntry) : Prop :=
  ∃ target, entry = .failed target (.unsupported "population-cascade-bound")

/-- No budget stop before the last entry. -/
def StopsLast (entries : List FanOutEntry) : Prop :=
  ∀ entry ∈ entries.dropLast, ¬ BoundStop entry

/-- At most `bound` receivers, cascades included, of which `passed` recorded no entry (a Conditional start whose
predicate is false still takes its receiver); the next receiver ends the fan-out as the budget stop, and the receivers
before it stay committed ([population, cascade bound](../../docs/kernel/semantics/POPULATION-SEMANTICS-SPEC.md#signal-broadcasts)). -/
def Budgeted (bound passed : Nat) (entries : List FanOutEntry) : Prop :=
  StopsLast entries ∧
    ((∀ entry ∈ entries, ¬ BoundStop entry) ∧ entries.length + passed ≤ bound ∨
      entries.length + passed = bound + 1 ∧ ∃ target,
        entries.getLast? = some (.failed target (.unsupported "population-cascade-bound")))

/-- A resolution's budget, `passed` receivers having recorded nothing. A `fanOut`'s entries are its receivers, a start's
`started` entry included; a `committed` cascade follows the delivery's target, which the budget does not count, so
every cascade receiver may spend it. -/
def ResolutionBudgeted (bound passed : Nat) : Resolution → Prop
  | .fanOut entries => Budgeted bound passed entries
  | .committed _ cascade => Budgeted bound passed cascade
  | .failed _ _ | .noMatch | .ambiguous | .rejected _ | .unsupported _ => True

/-- A command's budget: only an evaluation passes receivers, its false starts, whose count `EvaluationReaches` fixes;
every other command's receivers each record an entry. -/
def CommandBudgeted (bound : Nat) : Command → Resolution → Prop
  | .evaluateConditions _, resolution => ∃ passed, ResolutionBudgeted bound passed resolution
  | .publish _, resolution | .broadcast _, resolution | .timerStart _, resolution | .overrideJobPriority _, resolution =>
    ResolutionBudgeted bound 0 resolution

/-- Every command and every committed instance input of a run keeps the budget. A step result does not say which
command it answers, so a step may have passed receivers; an instance input's cascade reaches only Signal receivers, each
recording an entry. -/
def RunBudgeted (bound : Nat) (progress : Progress) : Prop :=
  (∀ step ∈ progress.steps, ∃ passed, ResolutionBudgeted bound passed step.resolution) ∧
    ∀ cascade ∈ progress.inputCascades, Budgeted bound 0 cascade.2

/-! ## Receiver order -/

/-- The receiver an entry reached. -/
def receiverOf : FanOutEntry → Receiver
  | .delivered target => .occurrence target
  | .started _ deploymentId _ startEvent => .start deploymentId startEvent
  | .skipped target => .occurrence target
  | .failed target _ => target

/-- A broadcast's explicit `order` is the order its own receivers are reached in, each leaving an entry (delivered,
skipped, failed or started); the cascades between them are interleaved depth-first, so the order is a sublist of what
was reached unless the budget stopped the fan-out (engine contract point 4). -/
def BroadcastFollowsOrder (order : List Receiver) (entries : List FanOutEntry) : Prop :=
  (∀ entry ∈ entries, ¬ BoundStop entry) → order.Sublist (entries.map receiverOf)

/-- An evaluation reaches its Conditional starts in `order` (the command's, else deploy and document order), each
taking one receiver of the budget: a start whose predicate is false (`falseStart`) records nothing, every other start its
entry, followed by the cascade it began. The first `considered` starts were reached, all of them unless the budget
stopped the fan-out ([population, Conditional start evaluations](../../docs/kernel/semantics/POPULATION-SEMANTICS-SPEC.md#conditional-start-evaluations)). -/
def EvaluationReaches (bound : Nat) (order : List Receiver) (falseStart : Receiver → Bool)
    (entries : List FanOutEntry) : Prop :=
  ∃ considered ≤ order.length,
    ((order.take considered).filter (!falseStart ·)).Sublist (entries.map receiverOf) ∧
    Budgeted bound ((order.take considered).filter falseStart).length entries ∧
    ((∀ entry ∈ entries, ¬ BoundStop entry) → considered = order.length)

/-- `first` may come before `second` in the defined linearization: each is one block of a snapshot under its tag, the
waiting receivers of one root instance's State under the root's identifier or a deployment's starts under its deploy
ordinal ([CIB-INT-0030](../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-int-0030--a-signal-reaches-a-snapshot-of-its-receivers-waiting-catches-by-instance-before-starts)).
No receiver's own identifier takes part: a called instance's differs from its root's. -/
def Precedes {α β : Type} [LE α] (first second : α × β) : Prop :=
  first.1 ≤ second.1

/-- `ordered` holds the blocks of `given` in the order of their tags, those of one tag as `given` has them; so each block
is there once for each time it was given, its list as it was. -/
structure Arranged {α β : Type} [LE α] [DecidableEq α] (given ordered : List (α × β)) : Prop where
  sorted : ordered.Pairwise Precedes
  kept : ∀ tag, ordered.filter (·.1 = tag) = given.filter (·.1 = tag)

/-- `receivers` is the snapshot of `waiting` and `starts` in the defined linearization: the roots' blocks whole, one after
the other, then the deployments'. The order within a block is its list's own: committed positions within one State
(`signalReceiversOf`), document order within one deployment. -/
def Linearized (waiting : List (String × List OccurrenceRef)) (starts : List (Nat × List Receiver))
    (receivers : List Receiver) : Prop :=
  ∃ roots deployments, Arranged waiting roots ∧ Arranged starts deployments ∧
    receivers = (roots.flatMap (·.2)).map .occurrence ++ deployments.flatMap (·.2)

/-- One arrangement fits: the tags order the blocks of different tags and `given` those of one. -/
theorem Arranged.unique {α β : Type} [LE α] [DecidableEq α] (antisymm : ∀ {a b : α}, a ≤ b → b ≤ a → a = b)
    {given : List (α × β)} : ∀ {one other : List (α × β)}, Arranged given one → Arranged given other → one = other := by
  have same : ∀ one other : List (α × β), one.Pairwise Precedes → other.Pairwise Precedes →
      (∀ tag, one.filter (·.1 = tag) = other.filter (·.1 = tag)) → one = other := by
    intro one
    induction one with
    | nil =>
      intro other _ _ kept
      cases other with
      | nil => rfl
      | cons head rest => simpa using kept head.1
    | cons first rest ih =>
      intro other sorted sorted' kept
      cases other with
      | nil => simpa using kept first.1
      | cons head rest' =>
        have inOther : first ∈ head :: rest' :=
          (List.mem_filter.mp (kept first.1 ▸ List.mem_filter.mpr ⟨List.mem_cons_self, by simp⟩)).1
        have inOne : head ∈ first :: rest :=
          (List.mem_filter.mp ((kept head.1).symm ▸ List.mem_filter.mpr ⟨List.mem_cons_self, by simp⟩)).1
        have tags : first.1 = head.1 := by
          rcases List.mem_cons.mp inOther with rfl | later
          · rfl
          · rcases List.mem_cons.mp inOne with rfl | later'
            · rfl
            · exact antisymm (List.rel_of_pairwise_cons sorted later') (List.rel_of_pairwise_cons sorted' later)
        have heads : first = head := by
          have at_ := kept first.1
          rw [List.filter_cons_of_pos (by simp), List.filter_cons_of_pos (by simp [tags])] at at_
          exact (List.cons.inj at_).1
        subst heads
        refine congrArg _ (ih rest' (List.pairwise_cons.mp sorted).2 (List.pairwise_cons.mp sorted').2 fun tag => ?_)
        have at_ := kept tag
        simp only [List.filter_cons] at at_
        split at at_
        · exact (List.cons.inj at_).2
        · exact at_
  exact fun {_ _} one other => same _ _ one.sorted other.sorted fun tag => (one.kept tag).trans (other.kept tag).symm

/-- A snapshot has one linearization. -/
theorem Linearized.unique {waiting : List (String × List OccurrenceRef)} {starts : List (Nat × List Receiver)}
    {one other : List Receiver} (first : Linearized waiting starts one) (second : Linearized waiting starts other) :
    one = other := by
  obtain ⟨roots, deployments, rooted, tail⟩ := first
  obtain ⟨deployed, rfl⟩ := tail
  obtain ⟨roots', deployments', rooted', tail'⟩ := second
  obtain ⟨deployed', rfl⟩ := tail'
  rw [rooted.unique String.le_antisymm rooted', deployed.unique Nat.le_antisymm deployed']

/-- A stable sort by the tags arranges the blocks. -/
theorem arranged_mergeSort {α β : Type} [LE α] [DecidableEq α] {le : α × β → α × β → Bool}
    (reads : ∀ a b, le a b = true ↔ a.1 ≤ b.1) (trans : ∀ {a b c : α}, a ≤ b → b ≤ c → a ≤ c)
    (total : ∀ a b : α, a ≤ b ∨ b ≤ a) (given : List (α × β)) : Arranged given (given.mergeSort le) := by
  have transitive : ∀ a b c : α × β, le a b → le b c → le a c := fun a b c ab bc =>
    (reads a c).mpr (trans ((reads a b).mp ab) ((reads b c).mp bc))
  have totally : ∀ a b : α × β, le a b || le b a := fun a b => by
    simpa only [Bool.or_eq_true, reads] using total a.1 b.1
  refine ⟨(List.pairwise_mergeSort transitive totally given).imp fun {a b} ordered => (reads a b).mp ordered, fun tag => ?_⟩
  have refl : ∀ a : α, a ≤ a := fun a => (total a a).elim id id
  have equal : (given.filter (·.1 = tag)).Pairwise (le · ·) :=
    List.pairwise_of_forall_mem_list fun a inA b inB => by
      have tagA : a.1 = tag := by simpa using (List.mem_filter.mp inA).2
      have tagB : b.1 = tag := by simpa using (List.mem_filter.mp inB).2
      exact (reads a b).mpr (tagA ▸ tagB ▸ refl _)
  have inside := (List.sublist_mergeSort transitive totally equal List.filter_sublist).filter (·.1 = tag)
  rw [List.filter_filter] at inside
  simp only [Bool.and_self] at inside
  exact (inside.eq_of_length ((List.mergeSort_perm given le).filter _).length_eq.symm).symm

/-- The kernel's linearization is the defined one, whatever the blocks hold: it keeps the order of the roots and each
root's list, a called instance's receivers among them. -/
theorem linearizeReceivers_linearized (waiting : List (String × List OccurrenceRef)) (starts : List (Nat × List Receiver)) :
    Linearized waiting starts (linearizeReceivers waiting starts) :=
  ⟨_, _, arranged_mergeSort (fun _ _ => decide_eq_true_iff) String.le_trans String.le_total waiting,
    arranged_mergeSort (fun _ _ => decide_eq_true_iff) Nat.le_trans Nat.le_total starts, rfl⟩

/-! ## Derived instance identity -/

/-- The entries a resolution reached. -/
def entriesOf : Resolution → List FanOutEntry
  | .fanOut entries => entries
  | .committed _ cascade => cascade
  | .failed _ _ | .noMatch | .ambiguous | .rejected _ | .unsupported _ => []

/-- Every instance a command or its cascade starts carries a derived identity: its command's own start's, the identity
of a start a throw in its cascade made, or, for a Timer start, the identity of the occurrence it fires, which no command
names. So a retry can never start a second instance (engine contract point 5,
[population, Timer starts](../../docs/kernel/semantics/POPULATION-SEMANTICS-SPEC.md#timer-starts)). -/
def StartsDerived (commandId : String) (entries : List FanOutEntry) : Prop :=
  ∀ entry ∈ entries, ∀ instanceId deploymentId version startEvent,
    entry = .started instanceId deploymentId version startEvent →
      instanceId = startedInstanceId commandId deploymentId startEvent ∨
        (∃ emitter, instanceId = cascadeInstanceId commandId deploymentId startEvent emitter) ∨
        ∃ dueMs, instanceId = timerInstanceId deploymentId startEvent dueMs

/-- What started an instance, spelled out: the command, the deployment and the start Event, and in a cascade the throw. -/
def spelledStart (commandId : String) (deploymentId : Nat) (startEvent : String) : Option OccurrenceRef → String
  | none => startText commandId deploymentId startEvent
  | some emitter => startText commandId deploymentId startEvent ++ emitterText emitter

/-- The identity of the instance so started. -/
def derivedStart (commandId : String) (deploymentId : Nat) (startEvent : String) : Option OccurrenceRef → String
  | none => startedInstanceId commandId deploymentId startEvent
  | some emitter => cascadeInstanceId commandId deploymentId startEvent emitter

/-- A spelled start goes on with a length after `start:`, so it never reads as a digest's form. -/
private theorem spelledStart_length (commandId : String) (deploymentId : Nat) (startEvent : String)
    (emitter : Option OccurrenceRef) :
    ∃ more, spelledStart commandId deploymentId startEvent emitter = "start:" ++ (toString commandId.utf8ByteSize ++ more) := by
  cases emitter <;> simp only [spelledStart, startText, lengthPrefixed, String.append_assoc] <;> exact ⟨_, rfl⟩

private theorem length_no_letter {lead more word rest : String} {letter : Char} {letters : List Char} {length : Nat}
    (spelled : word.toList = letter :: letters) (noDigit : letter.isDigit = false) :
    lead ++ (toString length ++ more) ≠ lead ++ (word ++ rest) := fun same => by
  have lists := congrArg String.toList same
  simp only [String.toList_append] at lists
  replace lists := List.append_cancel_left lists
  have digits : (toString length).toList = Nat.toDigits 10 length := Nat.toList_repr
  rw [spelled, digits, List.cons_append] at lists
  cases shape : Nat.toDigits 10 length with
  | nil => exact Nat.toDigits_ne_nil shape
  | cons first others =>
    rw [shape, List.cons_append] at lists
    have digit : first.isDigit := Nat.isDigit_of_mem_toDigits (b := 10) (n := length) (by decide +kernel) (by decide +kernel)
      (by rw [shape]; exact List.mem_cons_self ..)
    rw [(List.cons.inj lists).1, noDigit] at digit
    exact Bool.false_ne_true digit

private theorem spelledStart_apart (commandId : String) (deploymentId : Nat) (startEvent : String)
    (emitter : Option OccurrenceRef) (rest : String) :
    spelledStart commandId deploymentId startEvent emitter ≠ "start:sha256:" ++ rest := fun same => by
  obtain ⟨more, spelled⟩ := spelledStart_length commandId deploymentId startEvent emitter
  have lead : ("start:sha256:" : String) = "start:" ++ "sha256:" := by simp
  rw [spelled, lead, String.append_assoc] at same
  exact length_no_letter (letter := 's') (letters := ['h', 'a', '2', '5', '6', ':']) (by decide +kernel) (by decide +kernel) same

/-- **What a started instance's identity promises**: two starts share one only if their spelled texts are equal, or if both
texts are too long to be spelled out and collide under SHA-256. It speaks of texts alone: that a text determines the command,
the deployment, the start Event and the thrower it spells is not proved, nor that `sha256` is SHA-256, for which the published
vectors speak, nor anything of the names of Timer starts (`timer:`) and of called instances (`call:`). -/
theorem derived_apart {commandId commandId' : String} {deploymentId deploymentId' : Nat} {startEvent startEvent' : String}
    {emitter emitter' : Option OccurrenceRef}
    (same : derivedStart commandId deploymentId startEvent emitter = derivedStart commandId' deploymentId' startEvent' emitter') :
    spelledStart commandId deploymentId startEvent emitter = spelledStart commandId' deploymentId' startEvent' emitter' ∨
      Collide (spelledStart commandId deploymentId startEvent emitter) (spelledStart commandId' deploymentId' startEvent' emitter') := by
  have form : ∀ commandId deploymentId startEvent emitter, derivedStart commandId deploymentId startEvent emitter =
      derivedInstanceId (spelledStart commandId deploymentId startEvent emitter) deploymentId := by
    intro _ _ _ emitter
    cases emitter <;> rfl
  rw [form commandId, form commandId'] at same
  exact derivedInstanceId_apart (spelledStart_apart _ _ _ _) (spelledStart_apart _ _ _ _) same

/-- No two instances of a run share an identity. -/
def InstancesKeyed (instances : List Instance) : Prop :=
  (instances.map (·.state.instanceId)).Nodup

/-- The identity laws of a run together: one ledger binding per command, ordinals from 1, unique instances, and every
started instance present under a derived identity. -/
structure RunKeyed (progress : Progress) : Prop where
  ledger : LedgerKeyed progress.ledger
  numbered : Numbered progress.steps
  instances : InstancesKeyed progress.instances
  derived : ∀ step ∈ progress.steps, StartsDerived step.commandId (entriesOf step.resolution)
  inputsDerived : ∀ cascade ∈ progress.inputCascades, StartsDerived cascade.1 cascade.2
  present : ∀ step ∈ progress.steps, ∀ entry ∈ entriesOf step.resolution, ∀ instanceId deploymentId version startEvent,
    entry = .started instanceId deploymentId version startEvent → instanceId ∈ progress.instances.map (·.state.instanceId)

/-! ## Fan-out placement -/

/-- A delivery's snapshot is taken when its intent reaches the head of the work list: its receivers, in the explicit
order when one is given, else as the linearization listed them, take the intent's place ahead of the work after it, so a
receiver armed later is not in it; nothing is recorded or spent (CIB-INT-0030). -/
structure SnapshotPlaced (before after : FanOutMachine) (receivers : List Receiver) (order : Option (List Receiver)) :
    Prop where
  placed : ∃ emitter intent rest, before.pending = .intent emitter intent :: rest ∧
    (order.getD receivers).Perm receivers ∧
    ∃ emission, after.pending = (order.getD receivers).map (.receiver (some emission)) ++ rest
  recorded : after.reversed = before.reversed
  budget : after.budget = before.budget
  stopped : after.stopped = before.stopped
  command : after.commandId = before.commandId

/-- A reached receiver's entry is recorded, newest first, and the intents its committed step left go first, depth-first,
ahead of the receivers still pending; it spends one receiver (CIB-INT-0033). -/
structure RecordPlaced (before after : FanOutMachine) (entry : FanOutEntry) (intents : List BroadcastIntent)
    (emitter : String) : Prop where
  placed : ∃ emission receiver rest, before.pending = .receiver emission receiver :: rest ∧
    after.pending = intents.map (.intent emitter) ++ rest
  recorded : after.reversed = entry :: before.reversed
  budget : after.budget + 1 = before.budget
  stopped : after.stopped = before.stopped
  command : after.commandId = before.commandId

/-! ## Publication refusals -/

/-- The refusals among a publication's per-instance receiver scans. -/
def scanRefusals {α : Type} (scans : List (Except Failure α)) : List Failure :=
  scans.filterMap fun scan => match scan with
    | .error failure => some failure
    | .ok _ => none

/-- The code a refusal carries. -/
def codeOf (failure : Failure) : String := failure.code?.getD ""

/-- A publication any of whose per-instance receiver scans refuses resolves to a refusal carrying the least refused code
in the codes' string order and leaves every instance as it was: a refusal decides the resolution whatever the other
scans reach, and the law reads the scans only through membership, so the code never depends on the order the instances
or the host's registrations are scanned in (`ScanRefusalDecides.perm`;
[population semantics](../../docs/kernel/semantics/POPULATION-SEMANTICS-SPEC.md#message-key-correlation)). -/
def ScanRefusalDecides {α σ : Type} (scans : List (Except Failure α)) (resolution : Resolution)
    (before after : List σ) : Prop :=
  0 < (scanRefusals scans).length →
    after = before ∧ ∃ code, (resolution = .unsupported code ∨ resolution = .rejected code) ∧
      code ∈ (scanRefusals scans).map codeOf ∧ ∀ other ∈ (scanRefusals scans).map codeOf, code ≤ other

/-- Reordering the scans changes nothing the law asks. -/
theorem ScanRefusalDecides.perm {α σ : Type} {scans scans' : List (Except Failure α)} {resolution : Resolution}
    {before after : List σ} (moved : scans.Perm scans') :
    ScanRefusalDecides scans resolution before after ↔ ScanRefusalDecides scans' resolution before after := by
  have refusals : (scanRefusals scans).Perm (scanRefusals scans') := moved.filterMap _
  have codes := refusals.map codeOf
  simp only [ScanRefusalDecides, refusals.length_eq, codes.mem_iff]

/-! ## Non-vacuity -/

def refA : OccurrenceRef := { processInstanceId := "a", element := ⟨"Catch"⟩, activation := 1, role := .element }
def refB : OccurrenceRef := { processInstanceId := "b", element := ⟨"Catch"⟩, activation := 1, role := .element }
def stop : FanOutEntry := .failed (.occurrence refB) (.unsupported "population-cascade-bound")

theorem one_binding (result : StepResult) : LedgerKeyed [{ commandId := "c", digest := "d", result }] := by
  simp [LedgerKeyed]

theorem rebinding_rejected (result : StepResult) :
    ¬ LedgerKeyed [{ commandId := "c", digest := "d", result }, { commandId := "c", digest := "e", result }] := by
  simp [LedgerKeyed]

theorem replay_answers (progress : Progress) (entry : LedgerEntry) (atMs : Nat) :
    Replays progress { progress with steps := progress.steps ++
      [{ commandId := entry.commandId, ordinal := progress.steps.length + 1, atMs, resolution := entry.result.resolution }] }
      entry entry.digest atMs :=
  { answer := ⟨_, .inl ⟨rfl, rfl⟩, rfl⟩, registry := rfl, deployments := rfl, instances := rfl, ledger := rfl
    occurrences := rfl, inputFailures := rfl, inputCascades := rfl }

/-- A replay that starts another instance is no replay. -/
theorem second_start_rejected (progress : Progress) (entry : LedgerEntry) (digest : String) (atMs : Nat)
    (started : Instance) : ¬ Replays progress { progress with instances := started :: progress.instances } entry digest atMs :=
  fun replays => by simpa using replays.instances

theorem record_places_depth_first (intent : BroadcastIntent) :
    RecordPlaced { commandId := "c", pending := [.receiver none (.occurrence refA), .receiver none (.occurrence refB)], budget := 2 }
      { commandId := "c", pending := [.intent "a" intent, .receiver none (.occurrence refB)], reversed := [.delivered refA],
        budget := 1 }
      (.delivered refA) [intent] "a" :=
  { placed := ⟨_, _, _, rfl, rfl⟩, recorded := rfl, budget := rfl, stopped := rfl, command := rfl }

/-- Queueing a committed receiver's intents behind the pending receivers is breadth-first, not depth-first. -/
theorem breadth_first_rejected (intent : BroadcastIntent) :
    ¬ RecordPlaced { commandId := "c", pending := [.receiver none (.occurrence refA), .receiver none (.occurrence refB)], budget := 2 }
      { commandId := "c", pending := [.receiver none (.occurrence refB), .intent "a" intent], reversed := [.delivered refA],
        budget := 1 }
      (.delivered refA) [intent] "a" := fun placed => by
  obtain ⟨_, _, rest, facts⟩ := placed.placed
  obtain ⟨before, after⟩ := facts
  simp only [List.cons.injEq] at before
  obtain ⟨_, rfl⟩ := before
  simp at after

theorem snapshot_placed (intent : BroadcastIntent) (emission : Emission) :
    SnapshotPlaced { commandId := "c", pending := [.intent "a" intent], budget := 2 }
      { commandId := "c", pending := [.receiver (some emission) (.occurrence refB), .receiver (some emission) (.start 1 "S")],
        budget := 2 }
      [.occurrence refB, .start 1 "S"] none :=
  { placed := ⟨_, _, [], rfl, List.Perm.refl _, emission, rfl⟩, recorded := rfl, budget := rfl, stopped := rfl
    command := rfl }

/-- A receiver outside the snapshot, armed after it was taken, is not reached by the delivery. -/
theorem late_receiver_rejected (intent : BroadcastIntent) (emission : Emission) :
    ¬ SnapshotPlaced { commandId := "c", pending := [.intent "a" intent], budget := 2 }
      { commandId := "c", pending := [.receiver (some emission) (.occurrence refB),
          .receiver (some emission) (.start 1 "S"), .receiver (some emission) (.occurrence refA)], budget := 2 }
      [.occurrence refB, .start 1 "S"] none := fun placed => by
  obtain ⟨_, _, rest, facts⟩ := placed.placed
  obtain ⟨before, _, _, after⟩ := facts
  simp only [List.cons.injEq] at before
  obtain ⟨_, _, rfl⟩ := before
  simp at after

/-- Other content under a held identity answers the mismatch, never the recorded resolution, unless they coincide. -/
theorem mismatch_answer (entry : LedgerEntry) (resolution : Resolution) (other : entry.digest ≠ "other")
    (answers : ReplayAnswers entry "other" resolution) : resolution = .rejected "command-content-mismatch" := by
  rcases answers with ⟨same, _⟩ | ⟨_, rejected⟩
  · exact absurd same other
  · exact rejected

theorem within_budget : Budgeted 1 0 [.delivered refA] := by
  simp [Budgeted, StopsLast, BoundStop]

theorem stopped_at_budget : Budgeted 1 0 [.delivered refA, stop] := by
  simp [Budgeted, StopsLast, BoundStop, stop]

theorem over_budget_rejected : ¬ Budgeted 1 0 [.delivered refA, .delivered refB] := by
  simp [Budgeted, StopsLast]

theorem early_stop_rejected : ¬ Budgeted 2 0 [stop, .delivered refA] := by
  simp [Budgeted, StopsLast, BoundStop, stop]

/-- A passed receiver spends the budget: one false start leaves room for one entry of two, then the stop. -/
theorem passed_spends : Budgeted 2 1 [.delivered refA, stop] := by
  simp [Budgeted, StopsLast, BoundStop, stop]

theorem passed_over_budget_rejected : ¬ Budgeted 2 1 [.delivered refA, .delivered refB] := by
  simp [Budgeted, StopsLast]

/-- A delivery's target is not counted: its cascade may reach the whole budget, but no more. -/
theorem committed_cascade_budget : ResolutionBudgeted 1 0 (.committed refA [.delivered refB]) := by
  simp [ResolutionBudgeted, Budgeted, StopsLast, BoundStop]

theorem committed_over_budget_rejected : ¬ ResolutionBudgeted 1 0 (.committed refA [.delivered refA, .delivered refB]) := by
  simp [ResolutionBudgeted, Budgeted, StopsLast]

theorem follows_order : BroadcastFollowsOrder [.occurrence refA, .occurrence refB] [.delivered refA, .skipped refB] := by
  intro _
  simp [receiverOf]

theorem reversed_order_rejected :
    ¬ BroadcastFollowsOrder [.occurrence refA, .occurrence refB] [.delivered refB, .delivered refA] := by
  intro follows
  have reached := follows (by simp [BoundStop])
  have same := reached.eq_of_length (by simp)
  simp [receiverOf, refA, refB] at same

/-- Root `z` waits at its boundary `B`, then in the instance its Call `C` entered, and root `m` at a catch. -/
def boundaryZ : OccurrenceRef := { processInstanceId := "z", element := ⟨"B"⟩, activation := 1, role := .element }
def calledZ : OccurrenceRef := { processInstanceId := "call:1:z:1:C:1", element := ⟨"Catch"⟩, activation := 1, role := .element }
def refM : OccurrenceRef := { refA with processInstanceId := "m" }
def snapshotZM : List (String × List OccurrenceRef) := [("z", [boundaryZ, calledZ]), ("m", [refM])]

/-- `m` before `z`, each whole, then the starts, although the called instance's identifier comes before `m` as text. -/
theorem roots_whole : Linearized snapshotZM [(2, [.start 2 "S"]), (1, [.start 1 "S"])]
    [.occurrence refM, .occurrence boundaryZ, .occurrence calledZ, .start 1 "S", .start 2 "S"] := by
  have sorted : "m" ≤ "z" := by decide +kernel
  refine ⟨[("m", [refM]), ("z", [boundaryZ, calledZ])], [(1, [.start 1 "S"]), (2, [.start 2 "S"])],
    ⟨by simp [Precedes, sorted], fun tag => ?_⟩, ⟨by simp [Precedes], fun tag => ?_⟩, rfl⟩
  · by_cases one : "m" = tag
    · subst one; simp [snapshotZM]
    · by_cases other : "z" = tag <;> simp_all [snapshotZM]
  · by_cases one : 1 = tag
    · subst one; simp
    · by_cases other : 2 = tag <;> simp_all

/-- Ordering by each receiver's own identifier parts one State's receivers around another root's. -/
theorem called_apart_rejected : ¬ Linearized snapshotZM [(2, [.start 2 "S"]), (1, [.start 1 "S"])]
    [.occurrence calledZ, .occurrence refM, .occurrence boundaryZ, .start 1 "S", .start 2 "S"] := fun parted => by
  simpa [calledZ, refM] using roots_whole.unique parted

/-- The called instance's receiver, listed after the boundary, never goes before it. -/
theorem list_order_rejected : ¬ Linearized snapshotZM [(2, [.start 2 "S"]), (1, [.start 1 "S"])]
    [.occurrence refM, .occurrence calledZ, .occurrence boundaryZ, .start 1 "S", .start 2 "S"] := fun turned => by
  simpa [calledZ, boundaryZ] using roots_whole.unique turned

theorem root_order_rejected : ¬ Linearized snapshotZM [(2, [.start 2 "S"]), (1, [.start 1 "S"])]
    [.occurrence boundaryZ, .occurrence calledZ, .occurrence refM, .start 1 "S", .start 2 "S"] := fun turned => by
  simpa [boundaryZ, refM] using roots_whole.unique turned

theorem start_first_rejected : ¬ Linearized snapshotZM [(2, [.start 2 "S"]), (1, [.start 1 "S"])]
    [.start 1 "S", .occurrence refM, .occurrence boundaryZ, .occurrence calledZ, .start 2 "S"] := fun early => by
  simpa using roots_whole.unique early

/-- Two blocks of one identifier stay as the snapshot lists them. -/
theorem tie_kept : Linearized [("a", [refB]), ("a", [refA])] [] [.occurrence refB, .occurrence refA] :=
  ⟨_, _, ⟨by simp [Precedes], fun _ => rfl⟩, ⟨.nil, fun _ => rfl⟩, rfl⟩

theorem tie_turned_rejected : ¬ Linearized [("a", [refB]), ("a", [refA])] [] [.occurrence refA, .occurrence refB] :=
  fun turned => by simpa [refA, refB] using tie_kept.unique turned

def startS1 : Receiver := .start 1 "S1"
def startS2 : Receiver := .start 1 "S2"

/-- W2: start S1's predicate is false and S2's holds; S1 records nothing and still spends its receiver. -/
theorem false_start_passes :
    EvaluationReaches 2 [startS1, startS2] (· matches .start 1 "S1")
      [.started (startedInstanceId "c" 1 "S2") 1 1 "S2"] :=
  ⟨2, by simp, by simp [receiverOf, startS1, startS2], by simp [Budgeted, StopsLast, BoundStop, startS1, startS2],
    fun _ => rfl⟩

/-- A true start that records nothing is not an evaluation's reach. -/
theorem true_start_missing_rejected :
    ¬ EvaluationReaches 2 [startS1, startS2] (· matches .start 1 "S1") [] := by
  rintro ⟨considered, _, facts⟩
  obtain ⟨reached, _, all⟩ := facts
  have := all (by simp)
  subst this
  simp [startS1, startS2] at reached

theorem derived_start : StartsDerived "c" [.started (startedInstanceId "c" 1 "S") 1 1 "S"] := by
  intro entry member instanceId deploymentId version startEvent same
  simp only [List.mem_singleton] at member
  subst member
  cases same
  exact .inl rfl

/-- W1: a root Timer start `T` (`PT1M`) of deployment 1 deployed at 0, fired by `timerStart` at 60000, answers
`fanOut [started "timer:…"]`. -/
theorem timer_start_derived : StartsDerived "c" [.started (timerInstanceId 1 "T" 60000) 1 1 "T"] := by
  intro entry member instanceId deploymentId version startEvent same
  simp only [List.mem_singleton] at member
  subst member
  cases same
  exact .inr (.inr ⟨60000, rfl⟩)

theorem lost_binding_rejected (result : StepResult) :
    ¬ BindingsSurvive [{ commandId := "c", digest := "d", result }] [] := fun survive => by
  simpa using survive _ (List.mem_singleton_self _)

theorem duplicate_instances_rejected (started : Instance) : ¬ InstancesKeyed [started, started] := by
  simp [InstancesKeyed]

theorem empty_run_keyed : RunKeyed {} :=
  { ledger := by simp [LedgerKeyed], numbered := by simp [Numbered], instances := by simp [InstancesKeyed]
    derived := by simp, inputsDerived := by simp, present := by simp }

/-- Two scans refuse, one reaches nothing: the least code decides. -/
def refusingScans : List (Except Failure Unit) := [.error (.unsupported "b"), .ok (), .error (.unsupported "a")]

theorem least_refusal_decides : ScanRefusalDecides refusingScans (.unsupported "a") [0] [0] :=
  fun _ => ⟨rfl, "a", .inl rfl, by simp [refusingScans, scanRefusals, codeOf], by simp [refusingScans, scanRefusals, codeOf]⟩

/-- The first refusal in scan order is not the answer when a lesser code is refused. -/
theorem first_refusal_rejected : ¬ ScanRefusalDecides refusingScans (.unsupported "b") [0] [0] := by
  intro decides
  obtain ⟨_, code, chosen, refused⟩ := decides (by decide +kernel)
  have least := refused.2
  have named : code = "b" := by
    rcases chosen with same | same
    · exact (Resolution.unsupported.inj same).symm
    · exact Resolution.noConfusion same
  subst named
  exact absurd (least "a" (by simp [refusingScans, scanRefusals, codeOf])) (by decide +kernel)

/-- A refused publication that changes an instance is rejected. -/
theorem refusal_changing_rejected : ¬ ScanRefusalDecides refusingScans (.unsupported "a") [0] [1] :=
  fun decides => absurd (decides (by decide +kernel)).1 (by decide +kernel)

/-- Without a refusal the law asks nothing. -/
theorem no_refusal_free : ScanRefusalDecides [(.ok () : Except Failure Unit)] .noMatch [0] [1] :=
  fun refused => absurd refused (by decide +kernel)

/-! ## What a run reaches its instances through -/

/-- What `Step.step` keeps of an instance under its deployment's program: a step from a state that holds `good`, and a
start from none. -/
structure StepsKeep (hooks : Hooks) (good : Program → State → Prop) : Prop where
  step : ∀ program input before after, good program before → Step.step hooks program (some before) input = .ok after →
    good program after
  start : ∀ program input after, Step.step hooks program none input = .ok after → good program after

/-- Every instance holds `good` under its deployment's program. -/
def Held (good : Program → State → Prop) (instances : List Instance) : Prop :=
  ∀ member ∈ instances, good member.deployment.program member.state

variable {hooks : Hooks} {good : Program → State → Prop}

theorem Held.append {good : Program → State → Prop} {left right : List Instance} (one : Held good left) (two : Held good right) :
    Held good (left ++ right) := fun member inside => (List.mem_append.mp inside).elim (one member) (two member)

theorem Held.set {left : List Instance} (held : Held good left) (index : Nat) {member : Instance}
    (kept : good member.deployment.program member.state) : Held good (left.set index member) := fun other inside =>
  (List.mem_or_eq_of_mem_set inside).elim (held other) fun same => same ▸ kept

private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} (ran : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error => cases ran
  | ok a => exact ⟨a, by rfl, ran⟩

theorem startInstance_held (keeps : StepsKeep hooks good) {deployment : Deployment} {publicStart : String}
    {input : StartInput} {started : Option Instance} {entry : FanOutEntry}
    (ran : startInstance hooks deployment publicStart input = .ok (started, entry)) : Held good started.toList := by
  unfold startInstance at ran
  split at ran
  · split at ran
    · rename_i state stepped
      cases ran
      intro member inside
      simp only [Option.toList_some, List.mem_singleton] at inside
      subst inside
      exact keeps.start _ _ _ stepped
    · obtain ⟨_, _, ran⟩ := bind_ok ran; cases ran
      simp [Held]
  · cases ran

theorem reachOccurrence_held (keeps : StepsKeep hooks good) {member : Instance} {address : SignalAddress}
    {variables : List (String × Value)} {issuer : Option Issuer} {target : OccurrenceRef} {atMs : Nat} {state : State}
    (stepped : reachOccurrence hooks member.deployment.program member.state address variables issuer target atMs =
      .stepped (.ok state))
    (held : good member.deployment.program member.state) : good member.deployment.program state := by
  unfold reachOccurrence at stepped
  split at stepped
  · injection stepped with stepped
    exact keeps.step _ _ _ _ held stepped
  · cases stepped

theorem reachReceiver_held (keeps : StepsKeep hooks good) {registry : List Deployment} {atMs : Nat} {commandId : String}
    {instances : List Instance} {emission : Emission} {receiver : Receiver} {reached : Reached}
    (ran : reachReceiver hooks registry atMs commandId instances emission receiver = .ok reached)
    (held : Held good instances) : Held good reached.1 := by
  cases receiver with
  | occurrence target =>
    simp only [reachReceiver] at ran
    split at ran
    · cases ran; exact held
    · rename_i member index state found
      cases ran
      obtain ⟨pair, inside, picked⟩ := List.exists_of_findSome?_eq_some found
      split at picked
      · cases picked
      · rename_i outcome stepped
        simp only [Option.some.injEq, Prod.mk.injEq] at picked
        obtain ⟨same, _, ran⟩ := picked
        subst same ran
        exact held.set index (reachOccurrence_held keeps stepped (held _ (List.fst_mem_of_mem_zipIdx inside)) :)
    · obtain ⟨_, _, ran⟩ := bind_ok ran; cases ran; exact held
  | start deploymentId startEvent =>
    simp only [reachReceiver] at ran
    obtain ⟨⟨deployment, header⟩, _, ran⟩ := bind_ok ran
    obtain ⟨⟨started, entry⟩, starts, ran⟩ := bind_ok ran
    cases ran
    exact held.append (startInstance_held keeps starts)

theorem fanOut_held (keeps : StepsKeep hooks good) {registry : List Deployment} {atMs : Nat}
    {own : List Instance → Receiver → Except String Reached}
    (owned : ∀ instances receiver reached, own instances receiver = .ok reached → Held good instances → Held good reached.1)
    (fuel : Nat) {fanning after : Fanning} (ran : fanOut hooks registry atMs own fuel fanning = .ok after)
    (held : Held good fanning.instances) : Held good after.instances := by
  induction fuel generalizing fanning with
  | zero =>
    rw [fanOut.eq_def] at ran
    split at ran
    dsimp only at ran
    split at ran
    · cases ran; exact held
    all_goals first | (cases ran; done) | omega
  | succ fuel ih =>
    rw [fanOut.eq_def] at ran
    split at ran
    dsimp only at ran
    split at ran
    · cases ran; exact held
    · omega
    · omega
    · rename_i same
      injection same with same
      subst same
      split at ran
      · cases ran
      · exact ih ran held
    · rename_i emission _ _ same
      injection same with same
      subst same
      cases emission <;> dsimp only at ran <;> split at ran
      all_goals first
        | (cases ran; done)
        | exact ih ran (owned _ _ _ ‹own _ _ = _› held)
        | exact ih ran (reachReceiver_held keeps ‹reachReceiver _ _ _ _ _ _ _ = _› held)

theorem signalsOnly_held (instances : List Instance) (receiver : Receiver) (reached : Reached)
    (ran : signalsOnly instances receiver = .ok reached) : Held good instances → Held good reached.1 := by
  cases ran

theorem cascadeOf_held (keeps : StepsKeep hooks good) {registry : List Deployment} {commandId instanceId : String}
    {atMs budget : Nat} {instances : List Instance} {after : Fanning}
    (ran : cascadeOf hooks registry commandId atMs budget instances instanceId = .ok after) (held : Held good instances) :
    Held good after.instances := by
  unfold cascadeOf at ran
  split at ran
  · exact fanOut_held keeps signalsOnly_held _ ran held
  · cases ran

theorem cascadeCommitted_held (keeps : StepsKeep hooks good) {registry : List Deployment} {commandId : String}
    {atMs : Nat} {instances : List Instance} {delivered : Option String} {resolution : Resolution}
    {after : List Instance × Resolution}
    (ran : cascadeCommitted hooks registry commandId atMs instances delivered resolution = .ok after)
    (held : Held good instances) : Held good after.1 := by
  unfold cascadeCommitted at ran
  split at ran
  · split at ran
    · obtain ⟨fanning, cascaded, ran⟩ := bind_ok ran
      cases ran
      exact cascadeOf_held keeps cascaded held
    · cases ran
  · obtain ⟨fanning, cascaded, ran⟩ := bind_ok ran
    cases ran
    exact cascadeOf_held keeps cascaded held
  all_goals cases ran; exact held

theorem broadcast_held (keeps : StepsKeep hooks good) {registry : List Deployment} {instances : List Instance}
    {atMs : Nat} {sent : Broadcast} {after : List Instance × Resolution}
    (ran : broadcast hooks registry instances atMs sent = .ok after) (held : Held good instances) : Held good after.1 := by
  unfold broadcast at ran
  dsimp only at ran
  split at ran
  · obtain ⟨_, _, ran⟩ := bind_ok ran; cases ran; exact held
  split at ran
  · cases ran; exact held
  · split at ran
    · obtain ⟨fanning, fanned, ran⟩ := bind_ok ran
      cases ran
      exact fanOut_held keeps signalsOnly_held _ fanned held
    · cases ran; exact held

theorem evaluateConditions_held (keeps : StepsKeep hooks good) {registry : List Deployment} {instances : List Instance}
    {atMs : Nat} {evaluation : ConditionEvaluation} {after : List Instance × Resolution}
    (ran : evaluateConditions hooks registry instances atMs evaluation = .ok after) (held : Held good instances) :
    Held good after.1 := by
  have own : ∀ instances receiver (reached : Reached), evaluateStart hooks registry evaluation atMs instances receiver = .ok reached →
      Held good instances → Held good reached.1 := by
    intro instances receiver reached ran held
    cases receiver with
    | occurrence => cases ran
    | start deploymentId publicStart =>
      simp only [evaluateStart] at ran
      obtain ⟨⟨deployment, header⟩, _, ran⟩ := bind_ok ran
      dsimp only at ran
      split at ran
      · cases ran; exact held
      · obtain ⟨⟨started, entry⟩, starts, ran⟩ := bind_ok ran
        cases ran
        exact held.append (startInstance_held keeps starts)
      · obtain ⟨_, _, ran⟩ := bind_ok ran; cases ran; exact held
  unfold evaluateConditions at ran
  split at ran
  · obtain ⟨_, _, ran⟩ := bind_ok ran; cases ran; exact held
  split at ran
  · dsimp only at ran
    split at ran
    · cases ran; exact held
    · split at ran
      · obtain ⟨fanning, fanned, ran⟩ := bind_ok ran
        cases ran
        exact fanOut_held keeps own _ fanned held
      · cases ran; exact held
  · cases ran; exact held

theorem startFor_held (keeps : StepsKeep hooks good) {instances : List Instance} {publication : Publication}
    {atMs : Nat} {deployment : Deployment} {startEvent : ElementId} {channel : MessageChannel}
    {after : List Instance × Resolution}
    (ran : startFor hooks instances publication atMs deployment startEvent channel = .ok after) (held : Held good instances) :
    Held good after.1 := by
  unfold startFor at ran
  obtain ⟨⟨started, entry⟩, starts, ran⟩ := bind_ok ran
  cases ran
  exact held.append (startInstance_held keeps starts)

theorem publish_held (keeps : StepsKeep hooks good) {registry : List Deployment} {instances : List Instance}
    {atMs : Nat} {publication : Publication} {after : List Instance × Resolution × Option String}
    (ran : publish hooks registry instances atMs publication = .ok after) (held : Held good instances) :
    Held good after.1 := by
  unfold publish at ran
  dsimp only at ran
  repeat' split at ran
  all_goals first
    | (cases ran; done)
    | (cases ran; exact held)
    | (obtain ⟨_, _, ran⟩ := bind_ok ran; cases ran; exact held)
    | (obtain ⟨_, started, ran⟩ := bind_ok ran; cases ran; exact startFor_held keeps started held)
    | (cases ran; exact held.set _ (keeps.step _ _ _ _ (held _ (List.mem_of_getElem? ‹instances[_]? = some _›) :) ‹_›))

theorem timerStart_held (keeps : StepsKeep hooks good) {registry : List Deployment} {instances : List Instance}
    {consumed : List TimerOccurrence} {atMs : Nat} {fired : TimerStart}
    {after : List Instance × List TimerOccurrence × Resolution}
    (ran : timerStart hooks registry instances consumed atMs fired = .ok after) (held : Held good instances) :
    Held good after.1 := by
  unfold timerStart at ran
  dsimp only at ran
  repeat' split at ran
  all_goals first
    | (cases ran; done)
    | (cases ran; exact held)
    | (obtain ⟨⟨started, entry⟩, starts, ran⟩ := bind_ok ran; cases ran; exact held.append (startInstance_held keeps starts))

theorem route_held (keeps : StepsKeep hooks good) {progress : Progress} {atMs : Nat} {command : Command}
    {after : List Instance × List TimerOccurrence × Resolution} (ran : route hooks progress atMs command = .ok after)
    (held : Held good progress.instances) : Held good after.1 := by
  cases command with
  | publish publication =>
    simp only [route] at ran
    obtain ⟨⟨instances, resolution, delivered⟩, published, ran⟩ := bind_ok ran
    obtain ⟨⟨instances', resolution'⟩, cascaded, ran⟩ := bind_ok ran
    cases ran
    exact cascadeCommitted_held keeps cascaded (publish_held keeps published held)
  | timerStart fired =>
    simp only [route] at ran
    obtain ⟨⟨instances, occurrences, resolution⟩, started, ran⟩ := bind_ok ran
    obtain ⟨⟨instances', resolution'⟩, cascaded, ran⟩ := bind_ok ran
    cases ran
    exact cascadeCommitted_held keeps cascaded (timerStart_held keeps started held)
  | evaluateConditions evaluation =>
    simp only [route] at ran
    obtain ⟨⟨instances, resolution⟩, evaluated, ran⟩ := bind_ok ran
    cases ran
    exact evaluateConditions_held keeps evaluated held
  | broadcast sent =>
    simp only [route] at ran
    obtain ⟨⟨instances, resolution⟩, sent, ran⟩ := bind_ok ran
    cases ran
    exact broadcast_held keeps sent held
  | overrideJobPriority _ =>
    simp only [route] at ran
    cases ran
    exact held

theorem apply_held (keeps : StepsKeep hooks good) {admission : Program → Option String} {progress after : Progress}
    {stimulus : Stimulus} (ran : apply hooks admission progress stimulus = .ok after) (held : Held good progress.instances) :
    Held good after.instances := by
  cases stimulus with
  | deploy => simp only [apply] at ran; cases ran; exact held
  | deployRefused => simp only [apply] at ran; cases ran; exact held
  | withdraw => simp only [apply] at ran; cases ran; exact held
  | input instanceId definitionRef commandId input =>
    simp only [apply] at ran
    split at ran
    · cases ran; exact held
    · rename_i deployment found
      split at ran
      · obtain ⟨_, _, ran⟩ := bind_ok ran; cases ran; exact held
      · rename_i state stepped
        obtain ⟨fanning, cascaded, ran⟩ := bind_ok ran
        cases ran
        refine cascadeOf_held keeps cascaded (Held.append (fun member inside => held member (List.mem_filter.mp inside).1) ?_)
        intro member inside
        simp only [List.mem_singleton] at inside
        subst inside
        show good deployment.program state
        cases picked : progress.instances.find? (·.state.instanceId == instanceId) with
        | none => rw [picked] at stepped; exact keeps.start _ _ _ stepped
        | some member =>
          rw [picked] at stepped
          simp only [Progress.deploymentFor, picked] at found
          cases found
          exact keeps.step _ _ _ _ (held member (List.mem_of_find?_eq_some picked)) stepped
  | command issued atMs digest =>
    simp only [apply] at ran
    split at ran
    · cases ran; exact held
    · obtain ⟨routed, routes, ran⟩ := bind_ok ran
      cases ran
      exact route_held keeps routes held

/-- Every instance a committed run holds keeps what `Step.step` keeps: a run reaches an instance only through
`Step.step` of its deployment's program, from no state or from the one it holds. -/
theorem runStimuli_held (keeps : StepsKeep hooks good) {admission : Program → Option String} {stimuli : List Stimulus}
    {result : Result} (ran : runStimuli hooks admission stimuli = .ok result) : Held good result.instances := by
  have fold : ∀ (stimuli : List Stimulus) (progress after : Progress), Held good progress.instances →
      stimuli.foldlM (apply hooks admission) progress = .ok after → Held good after.instances := by
    intro stimuli
    induction stimuli with
    | nil => intro progress after held ran; cases ran; exact held
    | cons stimulus rest ih =>
      intro progress after held ran
      rw [List.foldlM_cons] at ran
      obtain ⟨next, applied, ran⟩ := bind_ok ran
      exact ih next after (apply_held keeps applied held) ran
  unfold runStimuli at ran
  obtain ⟨progress, folded, ran⟩ := bind_ok ran
  have held := fold stimuli {} progress (fun _ inside => by cases inside) folded
  dsimp only at ran
  split at ran
  · cases ran
    intro member inside
    exact held member (List.mem_mergeSort.mp inside)
  · cases ran

/-- Over a part that agrees on the fired deployment's key, a Timer start check answers alike. -/
theorem timerStartCheck_agrees (registry part : CompactRegistry) (keys names : List String)
    (agrees : Agrees registry part keys names) (deployment : Option DeploymentSummary)
    (keyed : ∀ named, deployment = some named → named.key ∈ keys) (startEvent : String) (dueMs atMs : Nat) (consumed : Bool) :
    timerStartCheck part deployment startEvent dueMs atMs consumed =
      timerStartCheck registry deployment startEvent dueMs atMs consumed := by
  cases deployment with
  | none => rfl
  | some named =>
    simp only [timerStartCheck, agrees.current named.key (keyed named rfl)]

/-! ## The criteria of a publication -/

/-- A publication's criteria are refused over the compact registry as over the readings of every registered deployment,
in registration order. -/
theorem publicationCriteriaRefusal_of (summaries : List DeploymentSummary) (publication : Publication) :
    publicationCriteriaRefusal (CompactRegistry.of summaries).readings publication =
      publicationCriteriaRefusal (summaries.map (·.messageCorrelation)) publication := by
  unfold publicationCriteriaRefusal
  exact Laws.State.criteriaRefusal_congr (fun _ => by rw [findSome?_filter, findSome?_filter, of_readings]) _ _

/-- A name reaches no Message start of a deployment whose names do not address. -/
theorem messageStartCandidates_described {program : Program} (name : String)
    (described : program.options.messageNames ≠ .addresses) : messageStartCandidates program (.name name) = [] := by
  refine List.filterMap_eq_nil_iff.mpr ?_
  rintro ⟨header, trigger⟩ _
  simp [described]

end Kernel.Laws.Population
