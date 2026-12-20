module

public import Kernel.Proofs.Concurrency
public import Kernel.Proofs.Concurrency.Ghost

/-! # Proofs: the ghost pairing over the closure relation (KD8)

P6's provenance-pairing lemma over the real closure relation (`Proofs.Concurrency.fire`, `Reaches`), L0's part: the
ghost invariant (`Ghost.Holds`) over a state's active items (`Active`: queued signals and tokens, idle checks) holds at
every state the closure relation reaches from the closure's start (`StartHolds`, `holds_derived`), so two distinct active
units enabled together there part at two siblings of one fan-out (`paired_enabled`), a `Concurrent` pair of its
mechanism, and under `Laws.Flow.Apart` what they do meets the diamond's premise (`apart'_enabled`).

The ghost is per closure (review F5): a committed state holds no active item, so the start's are the input micro-step's
births, and a parked arrival, which persists across commits, carries no lineage the invariant reads. The joins ready at
rest fire as one round, a unit of no item, which runs only once nothing active is live (`quiet_of_rest`), as the
instance's completion does: the rule gives the items it queues their lineages (`Rule.rest`), with none carried across
commits, since a Parallel join of the round holds an arrival parked in the closure, whose lineage the births before it may
give, and the fan-out of the round's joins (`Ghost.rejoinFan`) pairs an Inclusive join's continuation.

The ghost is the derivation's own (KD8, T4e), with no second step function: K5b fixes one `Rule` per closure, the
lineages at its start and the ghost `Birth` each committed unit run is, and `Derived` is the closure relation carrying
the lineages the rule derives along it (`derived_of_reaches`). Every ghost premise (`Steps`, `Unordered`,
`ExposedPairs`, `Idle.GroupDrains`) quantifies over derivations and reads only the derived lineages, never a lineage of
its own: a premise over every lineage satisfying `Holds` is false wherever two units run together, since a fan-out
ordering every pair parts any two items (review F1; `degenerate_refutes` is that lineage as a rule, which refutes only
itself, and `unordered_of_free` shows `Unordered` satisfiable). A rule is a proof device: whichever rule meets the
premises, an unordered parting is a `Concurrent` pair of real accounts (`Ghost.FanOut.pairs`).

What a unit's micro-step queues and removes is a hook body's fact, so the rule's births enter as one obligation
(`Steps`) that K5b discharges per unit kind of `fire` and per `Hooks` field from the hooks each kind runs: a signal its
`Step.signalWork` hook, a token `begin`'s dispatch to the element's `arrive*` hook and the completion pipeline (`leave`,
`select`, `writeOutputs`, `completed`, `outflow`), an idle check `completeScope`, `completeCall` or `completeBody`, a
round the firings of its joins, the finish `endInstance`. The cover each lineage branch gives an item is K5b's
footprint-soundness bound (`Bridge.Sound`) of the item's run-time effect (`effect`). The pairs a fan-out orders never
run together (`Unordered`, K5b: signals run before tokens and a batch in breadth order; a preempting resumption's first
visit removes the continuation it orders; the input ranks a contest).

A re-rooted item's partings are given directly (`Ghost.Birth.rerooted`): an idle scope's completion, which no single
lineage covers when Signal throws in two of its regions resume catchers outside it, since each region's branch
account stops below the Scope while each thrower's continuation ascends into its completion.
Nothing executable imports this module.
-/

@[expose] public section

/-! ## Proofs: one fan-out per queuing mechanism (KD8)

The pairing lemmas of KD8 finding 3, one per `QueuingMechanism`, each over its own mechanism only (KD7's pairwise scan):
each builds the `Ghost.FanOut` of one mechanism instance, whose `pairs` field is the lemma, that two distinct unordered
branches are a `Laws.Flow.Concurrent` pair of that mechanism. The ghost core (`Ghost.Holds.paired`) reads the pair off
the branches two items part at, so nothing pairs two mechanisms.

The blocks a Parallel join closes (#163) enter through the branch accounts: a split's or a Scope entry's branches stop at
the join when one closes the block (`Laws.Flow.SplitClosing`, `EntryClosing`), and two resumptions anchored in distinct
regions of one block stop at its join (`Crossing`, `Laws.Flow.Parted`). Which join closes a block, and which open
occurrences of one subscription stand at one anchor (`Occurrences`), are parameters with their specification, chosen by
whoever builds the fan-out (K5b's per-hook obligations), so no choice function enters the accounts. The pairs a fan-out
orders (`FanOut.ordered`) are those `Concurrent` leaves out: a resumption whose first visit removes the thrower's
continuation, the writer's entered children or the entry's begun work (`Preempts`, `Clears`), two Conditional
resumptions the input ranks (`Together`, `Contested`), two catchers of one raise, two handler runs whose subjects are
ordered or that cannot both exist.
-/

namespace Kernel.Proofs.Concurrency.Ghost

open Kernel Kernel.Laws.Flow

/-! ## Resumptions: the joins that part two and the occurrences of one -/

/-- `cross` names, for two resumptions, the join of a block whose distinct regions hold their anchors, the same join
either way round, or none when no block does. -/
structure Crossing (program : Program) (cross : Visit → Visit → Option ElementId) : Prop where
  comm : ∀ visit other, cross visit other = cross other visit
  closed : ∀ visit other join, cross visit other = some join → CrossRegion program visit other join
  open_ : ∀ visit other, cross visit other = none → ∀ join, ¬ CrossRegion program visit other join

theorem Crossing.parted {program : Program} {cross : Visit → Visit → Option ElementId} (crossing : Crossing program cross)
    (visit other : Visit) : Parted program visit other (cross visit other) := by
  cases joined : cross visit other with
  | some join => exact crossing.closed visit other join joined
  | none => exact crossing.open_ visit other joined

/-- The open occurrences of each subscription one throw or write resumes, numbered (`open_`), and which two of them stand
at one anchor in one occurrence of its level (`together`): those need an anchor two tokens may wait at (`TwiceThere`), and
any other two a holder telling them apart (`Holder`). -/
structure Occurrences (program : Program) where
  open_ : Visit → Nat → Prop
  together : Visit → Nat → Nat → Prop
  comm : ∀ visit n m, together visit n m ↔ together visit m n
  twice : ∀ visit n m, n ≠ m → open_ visit n → open_ visit m → together visit n m → TwiceThere program visit
  apart : ∀ visit n m, n ≠ m → open_ visit n → open_ visit m → ¬ together visit n m → ∃ holder, Holder program visit holder

open Classical in
/-- A resumption's path against a second open occurrence of its own subscription, which the broadcast that took `taken` resumes: the
whole path when one anchor holds both (`itselfPath`), else in another occurrence of a holder (`itselfAt`). -/
noncomputable def twinArm (program : Program) (taken : Thing → Prop) (occurrences : Occurrences program) (visit : Visit)
    (n m : Nat) : Account :=
  if occurrences.together visit n m then itselfPath program taken visit else itselfAt program taken visit

/-! ## split -/

def splitTags (program : Program) (source : ElementId) : Tag → Prop
  | .flow flow => Leaving program source flow
  | _ => False

def splitArms (program : Program) (source : ElementId) (closing : Option ElementId) : Tag → Tag → Account
  | .flow flow, _ => (branch program source closing flow).account program
  | _, _ => Account.none

/-- **The split's pairing lemma**: two flows leaving one split are a `Concurrent .split` pair, to the join
closing the block it begins when one does. -/
def splitFan (program : Program) (source : ElementId) (closing : Option ElementId) (forks : Forks program source)
    (closes : SplitClosing program source closing)
    (resolved : ∀ id, Leaving program source id → ∃ flow ∈ program.flows, flow.id = id ∧ flow.source = source) :
    FanOut program where
  mechanism := .split
  tags := splitTags program source
  arm := splitArms program source closing
  ordered _ _ := False
  pairs s t distinct ts tt _ _ := by
    match s, t, ts, tt with
    | .flow own, .flow other, ts, tt =>
      obtain ⟨flow, member, same, from_⟩ := resolved own ts
      subst same from_
      have apart : other ≠ flow.id := fun h => distinct (by rw [h])
      exact .inl (.split member forks tt apart closes .paths)
    | .child _, _, ts, _ | .resumed _ _, _, ts, _ | .index _, _, ts, _ | .continuation, _, ts, _ => exact ts.elim
    | .flow _, .child _, _, tt | .flow _, .resumed _ _, _, tt | .flow _, .index _, _, tt | .flow _, .continuation, _, tt =>
      exact tt.elim

/-! ## entered -/

def enteredTags (program : Program) (header : Header) : Tag → Prop
  | .child id => ∃ child, EnteredChildren program header.id child ∧ child.header.id = id ∧ program.element? id = some child
  | _ => False

def enteredArms (program : Program) (scope : ElementId) (closing : Option ElementId) : Tag → Tag → Account
  | .child id, _ => ((program.element? id).map fun child => (enteredChild program scope closing child).account program).getD
      Account.none
  | _, _ => Account.none

/-- **The entry's pairing lemma**: two children one entry of a Scope begins are a `Concurrent .entered` pair, to
the join closing the block the entry begins when one does. -/
def enteredFan (program : Program) (scope : Element) (header : Header) (payload : ScopePayload)
    (member : scope ∈ program.elements) (isScope : scope.scope? = some (header, payload)) (closing : Option ElementId)
    (closes : EntryClosing program scope closing) : FanOut program where
  mechanism := .entered
  tags := enteredTags program header
  arm := enteredArms program header.id closing
  ordered _ _ := False
  pairs s t distinct ts tt _ _ := by
    match s, t, ts, tt with
    | .child own, .child other, ts, tt =>
      obtain ⟨first, entered, rfl, found⟩ := ts
      obtain ⟨second, entered', rfl, found'⟩ := tt
      have apart : first.header.id ≠ second.header.id := fun h => distinct (by rw [h])
      refine .inl ?_
      simp only [enteredArms, found, found', Option.map_some, Option.getD_some]
      exact .entered member isScope entered entered' apart closes .paths
    | .flow _, _, ts, _ | .resumed _ _, _, ts, _ | .index _, _, ts, _ | .continuation, _, ts, _ => exact ts.elim
    | .child _, .flow _, _, tt | .child _, .resumed _ _, _, tt | .child _, .index _, _, tt
    | .child _, .continuation, _, tt => exact tt.elim

/-! ## instances -/

def instanceTags : Tag → Prop
  | .index _ => True
  | _ => False

/-- **The instances' pairing lemma**: two instances of one parallel Multi-Instance body, numbered apart, are a
`Concurrent .instances` pair of the account `InstancePair` gives every instance. -/
def instancesFan (program : Program) (body : Element) (loop : MultiInstance) (account : Account)
    (member : body ∈ program.elements) (looping : Loop body loop) (parallel : loop.mode = .parallel)
    (pair : InstancePair program body loop account account) : FanOut program where
  mechanism := .instances
  tags := instanceTags
  arm _ _ := account
  ordered _ _ := False
  pairs _ _ _ _ _ _ _ := .inl (.instances member looping parallel pair)

/-! ## signalled -/

/-- A resumption or the thrower's continuation of one Signal throw, each open occurrence of a subscription its own. -/
def signalTags (program : Program) (thrower : Element) (occurrences : Occurrences program) : Tag → Prop
  | .continuation => True
  | .resumed visit occurrence => SignalWake program thrower visit ∧ occurrences.open_ visit occurrence
  | _ => False

open Classical in
noncomputable def signalArms (program : Program) (thrower : Element) (cross : Visit → Visit → Option ElementId)
    (occurrences : Occurrences program) : Tag → Tag → Account
  | .continuation, _ =>
    ((continuationOf program thrower).account program).startedBy (TakenBy program thrower)
  | .resumed visit n, .resumed other m =>
    if visit = other then twinArm program (TakenBy program thrower) occurrences visit n m
    else signalPath program thrower visit (Around program other) (cross visit other)
  | .resumed visit _, _ => signalPath program thrower visit (Encloses program thrower.header.id)
  | _, _ => Account.none

def signalOrdered (program : Program) (thrower : Element) : Tag → Tag → Prop
  | .resumed visit _, .continuation => Preempts program visit thrower
  | _, _ => False

/-- **The Signal throw's pairing lemma**: its continuation against each resumption that does not remove it first,
two resumptions (closed by a block's join when one holds their anchors apart), and a resumption against a second
occurrence of its own subscription are `Concurrent .signalled` pairs. -/
noncomputable def signalFan (program : Program) (thrower : Element) (cross : Visit → Visit → Option ElementId)
    (occurrences : Occurrences program) (member : thrower ∈ program.elements) (throws : Laws.Flow.SignalThrow thrower)
    (crossing : Crossing program cross) : FanOut program where
  mechanism := .signalled
  tags := signalTags program thrower occurrences
  arm := signalArms program thrower cross occurrences
  ordered := signalOrdered program thrower
  pairs s t distinct ts tt os ot := by
    match s, t, ts, tt, os, ot with
    | .continuation, .continuation, _, _, _, _ => exact absurd rfl distinct
    | .continuation, .resumed visit _, _, tt, _, ot =>
      exact .inl (.signalled member throws (.continuation tt.1 ot))
    | .resumed visit _, .continuation, ts, _, os, _ =>
      exact .inr (.signalled member throws (.continuation ts.1 os))
    | .resumed visit n, .resumed other m, ts, tt, _, _ =>
      refine .inl (.signalled member throws ?_)
      simp only [signalArms, twinArm]
      by_cases same : visit = other
      · subst same
        have apart : n ≠ m := fun h => distinct (by rw [h])
        have swapped := occurrences.comm visit n m
        simp only [↓reduceIte]
        by_cases together : occurrences.together visit n m <;> simp only [together, ← swapped, ↓reduceIte]
        · exact .together ts.1 (occurrences.twice visit n m apart ts.2 tt.2 together)
        · obtain ⟨holder, held⟩ := occurrences.apart visit n m apart ts.2 tt.2 together
          exact .itself ts.1 held
      · simp only [same, Ne.symm same, ↓reduceIte]
        rw [crossing.comm other visit]
        exact .resumed ts.1 tt.1 same (crossing.parted visit other)
    | .flow _, _, ts, _, _, _ | .child _, _, ts, _, _, _ | .index _, _, ts, _, _, _ => exact ts.elim
    | .continuation, .flow _, _, tt, _, _ | .continuation, .child _, _, tt, _, _ | .continuation, .index _, _, tt, _, _
    | .resumed _ _, .flow _, _, tt, _, _ | .resumed _ _, .child _, _, tt, _, _ | .resumed _ _, .index _, _, tt, _, _ =>
      exact tt.elim

/-! ## escalated -/

def escalationTags (program : Program) (thrower : Element) : Tag → Prop
  | .continuation => True
  | .resumed visit _ => Catcher program thrower visit ∧ NonInterrupting visit
  | _ => False

def escalationArms (program : Program) (thrower : Element) : Tag → Tag → Account
  | .continuation, _ => (continuationOf program thrower).account program
  | .resumed visit _, _ => (pathOf program visit (Encloses program thrower.header.id)).account program
  | _, _ => Account.none

/-- Two catchers of one raise: the raise resumes one catcher, so they never run together. -/
def escalationOrdered : Tag → Tag → Prop
  | .resumed _ _, .resumed _ _ => True
  | _, _ => False

/-- **The Escalation throw's pairing lemma**: its continuation against a catcher that does not interrupt it is a
`Concurrent .escalated` pair. -/
def escalationFan (program : Program) (thrower : Element) (member : thrower ∈ program.elements)
    (escalates : Escalates thrower) : FanOut program where
  mechanism := .escalated
  tags := escalationTags program thrower
  arm := escalationArms program thrower
  ordered := escalationOrdered
  pairs s t distinct ts tt os _ := by
    match s, t, ts, tt, os with
    | .continuation, .continuation, _, _, _ => exact absurd rfl distinct
    | .continuation, .resumed _ _, _, tt, _ => exact .inl (.escalated member escalates tt.1 tt.2)
    | .resumed _ _, .continuation, ts, _, _ => exact .inr (.escalated member escalates ts.1 ts.2)
    | .resumed _ _, .resumed _ _, _, _, os => exact absurd trivial os
    | .flow _, _, ts, _, _ | .child _, _, ts, _, _ | .index _, _, ts, _, _ => exact ts.elim
    | .continuation, .flow _, _, tt, _ | .continuation, .child _, _, tt, _ | .continuation, .index _, _, tt, _
    | .resumed _ _, .flow _, _, tt, _ | .resumed _ _, .child _, _, tt, _ | .resumed _ _, .index _, _, tt, _ =>
      exact tt.elim

/-! ## writes -/

/-- A Conditional resumption's path against another of one write or arming, below the Scopes and Calls the two share and no
further than the join closing the block that parts them. -/
def rivalArm (program : Program) (cross : Visit → Visit → Option ElementId) (visit other : Visit) : Account :=
  (pathOf program visit (Around program other) (cross visit other)).account program

open Classical in
/-- A Conditional resumption's path against another of one write, a second occurrence of itself included (`twinArm`). -/
noncomputable def conditionalArm (program : Program) (cross : Visit → Visit → Option ElementId)
    (occurrences : Occurrences program) (visit : Visit) (n : Nat) (other : Visit) (m : Nat) : Account :=
  if visit = other then twinArm program (fun _ => False) occurrences visit n m else rivalArm program cross visit other

/-- The writer's names are not empty. -/
def Writes (program : Program) (writer : Element) : Prop :=
  (Written program writer).names ≠ [] ∨ (Written program writer).all = true

def writeTags (program : Program) (writer : Element) (occurrences : Occurrences program) : Tag → Prop
  | .continuation => Writes program writer
  | .child id => Writes program writer ∧ ∃ header payload subscription, writer.scope? = some (header, payload) ∧
      payload.kind.start? = some subscription ∧ id = header.id
  | .resumed visit occurrence => WriteWakes program (Written program writer) visit ∧
      ¬ ClosedRelease program writer visit ∧ occurrences.open_ visit occurrence
  | _ => False

open Classical in
noncomputable def writeArms (program : Program) (writer : Element) (cross : Visit → Visit → Option ElementId)
    (occurrences : Occurrences program) : Tag → Tag → Account
  | .continuation, .resumed visit _ =>
    (resumptionOf program writer (decide (Preempts program visit writer))).account program
  | .continuation, _ => (resumptionOf program writer false).account program
  | .child id, _ => (enteredFrom program id).account program
  | .resumed visit n, .resumed other m => conditionalArm program cross occurrences visit n other m
  | .resumed visit _, _ => wakePath program writer visit
  | _, _ => Account.none

/-- A resumption whose first visit removes the writer beside its entered children, two the input ranks in one contest or that one write does not
make true together, two that can never be pending together (`PendingApart`), and the writer's
continuation beside its own entry, which one token runs. -/
def writeOrdered (program : Program) (writer : Element) : Tag → Tag → Prop
  | .resumed visit _, .child _ => Preempts program visit writer
  | .resumed visit _, .resumed other _ =>
    visit ≠ other ∧ (¬ Together program visit other ∨ PendingApart program visit other)
  | .continuation, .child _ => True
  | _, _ => False

/-- Two wakes of one write, as a `Concurrent .writes` pair under the element holding the first: a second occurrence of
one, or two together, closed when a block holds them apart. -/
theorem conditional_writes {program : Program} {cross : Visit → Visit → Option ElementId} (crossing : Crossing program cross)
    {occurrences : Occurrences program} {visit other : Visit} {n m : Nat} (distinct : Tag.resumed visit n ≠ Tag.resumed other m)
    {written written' : NameSet} (catching : WriteWakes program written visit)
    (catching' : WriteWakes program written' other)
    (first : occurrences.open_ visit n) (second : occurrences.open_ other m)
    (together : ¬ (visit ≠ other ∧ (¬ Together program visit other ∨ PendingApart program visit other))) :
    Concurrent program .writes (conditionalArm program cross occurrences visit n other m)
      (conditionalArm program cross occurrences other m visit n) := by
  obtain ⟨holder, held, catches⟩ := catching.owned
  have catching' : Wakeable program other := ⟨written', catching'⟩
  simp only [conditionalArm, twinArm, rivalArm]
  by_cases same : visit = other
  · subst same
    have apart : n ≠ m := fun h => distinct (by rw [h])
    have swapped := occurrences.comm visit n m
    simp only [↓reduceIte]
    by_cases one : occurrences.together visit n m <;> simp only [one, ← swapped, ↓reduceIte]
    · exact .writes held (.together catches (occurrences.twice visit n m apart first second one))
    · obtain ⟨id, holds⟩ := occurrences.apart visit n m apart first second one
      exact .writes held (.itself catches holds)
  · simp only [same, Ne.symm same, ↓reduceIte]
    rw [crossing.comm other visit]
    have both : Together program visit other := Classical.byContradiction fun no => together ⟨same, .inl no⟩
    have kept : ¬ PendingApart program visit other := fun held => together ⟨same, .inr held⟩
    exact .writes held (.rivals catches catching' both kept (crossing.parted visit other))

theorem continuation_writes {program : Program} {writer : Element} {visit : Visit} (member : writer ∈ program.elements)
    (wrote : Writes program writer) (wakes : WriteWakes program (Written program writer) visit)
    (open_ : ¬ ClosedRelease program writer visit) {cross : Visit → Visit → Option ElementId}
    {occurrences : Occurrences program} {n : Nat} :
    Concurrent program .writes (writeArms program writer cross occurrences .continuation (.resumed visit n))
      (writeArms program writer cross occurrences (.resumed visit n) .continuation) := by
  simp only [writeArms]
  by_cases preempts : Preempts program visit writer
  · simp only [preempts, decide_true]
    exact .writes member (.signals wrote wakes open_ preempts)
  · simp only [preempts, decide_false]
    exact .writes member (.continuation wrote wakes open_ preempts)

/-- **The write's pairing lemma**: what follows the writer's completion against each resumption its write may make true,
an Event Sub-Process writer's entered children against one whose first visit does not remove it, and two such
resumptions, are `Concurrent .writes` pairs. -/
noncomputable def writeFan (program : Program) (writer : Element) (cross : Visit → Visit → Option ElementId)
    (occurrences : Occurrences program) (member : writer ∈ program.elements) (crossing : Crossing program cross) :
    FanOut program where
  mechanism := .writes
  tags := writeTags program writer occurrences
  arm := writeArms program writer cross occurrences
  ordered := writeOrdered program writer
  pairs s t distinct ts tt os ot := by
    match s, t, ts, tt, os, ot with
    | .continuation, .continuation, _, _, _, _ => exact absurd rfl distinct
    | .child _, .child _, ts, tt, _, _ =>
      obtain ⟨_, header, _, entered⟩ := ts
      obtain ⟨_, isScope, _, rfl⟩ := entered
      obtain ⟨_, header', _, entered'⟩ := tt
      obtain ⟨_, isScope', _, rfl⟩ := entered'
      cases isScope.symm.trans isScope'
      exact absurd rfl distinct
    | .continuation, .child _, _, _, os, _ => exact absurd trivial os
    | .child _, .continuation, _, _, _, ot => exact absurd trivial ot
    | .continuation, .resumed visit _, ts, tt, _, _ => exact .inl (continuation_writes member ts tt.1 tt.2.1)
    | .resumed visit _, .continuation, ts, tt, _, _ => exact .inr (continuation_writes member tt ts.1 ts.2.1)
    | .child _, .resumed visit _, ts, tt, _, ot =>
      obtain ⟨wrote, header, payload, entered⟩ := ts
      obtain ⟨subscription, isScope, started, rfl⟩ := entered
      exact .inl (.writes member (.inside wrote tt.1 tt.2.1 ot isScope started))
    | .resumed visit _, .child _, ts, tt, os, _ =>
      obtain ⟨wrote, header, payload, entered⟩ := tt
      obtain ⟨subscription, isScope, started, rfl⟩ := entered
      exact .inr (.writes member (.inside wrote ts.1 ts.2.1 os isScope started))
    | .resumed visit n, .resumed other m, ts, tt, os, _ =>
      exact .inl (conditional_writes crossing distinct ts.1 tt.1 ts.2.2 tt.2.2 os)
    | .flow _, _, ts, _, _, _ | .index _, _, ts, _, _, _ => exact ts.elim
    | .continuation, .flow _, _, tt, _, _ | .continuation, .index _, _, tt, _, _ | .child _, .flow _, _, tt, _, _
    | .child _, .index _, _, tt, _, _ | .resumed _ _, .flow _, _, tt, _, _ | .resumed _ _, .index _, _, tt, _, _ =>
      exact tt.elim

def firedTags (program : Program) (writer : Element) (boundary : Boundary) (occurrences : Occurrences program) :
    Tag → Prop
  | .continuation => catchWrites boundary.subscription ≠ []
  | .resumed visit occurrence => WriteWakes program { names := catchWrites boundary.subscription } visit ∧
      ¬ ClosedRelease program writer visit ∧ occurrences.open_ visit occurrence
  | _ => False

noncomputable def firedArms (program : Program) (writer : Element) (boundary : Boundary)
    (cross : Visit → Visit → Option ElementId) (occurrences : Occurrences program) : Tag → Tag → Account
  | .continuation, _ => (boundaryPath program boundary).account program
  | .resumed visit n, .resumed other m => conditionalArm program cross occurrences visit n other m
  | .resumed visit _, _ => wakePath program writer visit
  | _, _ => Account.none

def firedOrdered (program : Program) : Tag → Tag → Prop
  | .resumed visit _, .resumed other _ =>
    visit ≠ other ∧ (¬ Together program visit other ∨ PendingApart program visit other)
  | _, _ => False

/-- **A writing boundary's pairing lemma**: the path its firing starts against each resumption its catch's writes may
make true, and two such resumptions, are `Concurrent .writes` pairs. -/
noncomputable def firedFan (program : Program) (writer : Element) (envelope : Envelope) (boundary : Boundary)
    (cross : Visit → Visit → Option ElementId) (occurrences : Occurrences program) (member : writer ∈ program.elements)
    (enveloped : writer.envelope? = some envelope) (attached : boundary ∈ envelope.boundaries)
    (crossing : Crossing program cross) : FanOut program where
  mechanism := .writes
  tags := firedTags program writer boundary occurrences
  arm := firedArms program writer boundary cross occurrences
  ordered := firedOrdered program
  pairs s t distinct ts tt os _ := by
    match s, t, ts, tt, os with
    | .continuation, .continuation, _, _, _ => exact absurd rfl distinct
    | .continuation, .resumed visit _, ts, tt, _ =>
      exact .inl (.writes member (.fired enveloped attached ts tt.1 tt.2.1))
    | .resumed visit _, .continuation, ts, tt, _ =>
      exact .inr (.writes member (.fired enveloped attached tt ts.1 ts.2.1))
    | .resumed visit n, .resumed other m, ts, tt, os =>
      exact .inl (conditional_writes crossing distinct ts.1 tt.1 ts.2.2 tt.2.2 os)
    | .flow _, _, ts, _, _ | .child _, _, ts, _, _ | .index _, _, ts, _, _ => exact ts.elim
    | .continuation, .flow _, _, tt, _ | .continuation, .child _, _, tt, _ | .continuation, .index _, _, tt, _
    | .resumed _ _, .flow _, _, tt, _ | .resumed _ _, .child _, _, tt, _ | .resumed _ _, .index _, _, tt, _ =>
      exact tt.elim

/-! ## compensating -/

def compensationTags (program : Program) (thrower : Element) (handlerOf : Nat → Element) : Tag → Prop
  | .index run => HandlersOf program thrower (handlerOf run)
  | _ => False

def compensationArms (program : Program) (handlerOf : Nat → Element) : Tag → Tag → Account
  | .index run, _ => handlerAccount program (handlerOf run)
  | _, _ => Account.none

/-- Two handler runs that cannot both exist (`TwoRuns`) or whose subjects every run orders (`Ordered`). -/
def compensationOrdered (program : Program) (handlerOf : Nat → Element) : Tag → Tag → Prop
  | .index first, .index second =>
    ¬ TwoRuns program (handlerOf first) (handlerOf second) ∨ Ordered program (handlerOf first) (handlerOf second)
  | _, _ => False

/-- **The Compensation throw's pairing lemma**: two handler runs one throw begins, run `n` of the handler
`handlerOf n`, are a `Concurrent .compensating` pair unless they cannot both exist or their subjects are ordered. -/
def compensationFan (program : Program) (thrower : Element) (handlerOf : Nat → Element)
    (member : thrower ∈ program.elements) (compensates : Compensates program thrower) : FanOut program where
  mechanism := .compensating
  tags := compensationTags program thrower handlerOf
  arm := compensationArms program handlerOf
  ordered := compensationOrdered program handlerOf
  pairs s t _ ts tt os _ := by
    match s, t, ts, tt, os with
    | .index first, .index second, ts, tt, os =>
      have two : TwoRuns program (handlerOf first) (handlerOf second) :=
        Classical.byContradiction fun no => os (.inl no)
      exact .inl (.compensating member compensates ts tt two fun ordered => os (.inr ordered))
    | .flow _, _, ts, _, _ | .child _, _, ts, _, _ | .resumed _ _, _, ts, _, _ | .continuation, _, ts, _, _ =>
      exact ts.elim
    | .index _, .flow _, _, tt, _ | .index _, .child _, _, tt, _ | .index _, .resumed _ _, _, tt, _
    | .index _, .continuation, _, tt, _ => exact tt.elim

/-! ## armed -/

def armTags (program : Program) (element : Element) : Tag → Prop
  | .continuation => True
  | .resumed visit occurrence => Armed program element visit ∧ occurrence = 0
  | _ => False

def armArms (program : Program) (element : Element) (cross : Visit → Visit → Option ElementId) :
    Tag → Tag → Account
  | .continuation, .resumed visit _ => (armedBeside program element visit).account program
  | .resumed visit _, .resumed other _ => rivalArm program cross visit other
  | .resumed visit _, _ => (pathOf program visit (ArmedAround program element visit)).account program
  | _, _ => Account.none

/-- A firing that clears the entry's begun work, and two firings of one contest, which the input ranks. -/
def armOrdered (program : Program) (element : Element) : Tag → Tag → Prop
  | .resumed visit _, .continuation => Clears program element visit
  | .resumed visit _, .resumed other _ => Contested program visit other
  | _, _ => False

/-- **The arming's pairing lemma**: each firing against what it stands beside unless it clears it, and two
firings in distinct contests (closed by a block's join when one holds their anchors apart), are `Concurrent .armed`
pairs. -/
def armFan (program : Program) (element : Element) (cross : Visit → Visit → Option ElementId)
    (member : element ∈ program.elements) (crossing : Crossing program cross) : FanOut program where
  mechanism := .armed
  tags := armTags program element
  arm := armArms program element cross
  ordered := armOrdered program element
  pairs s t distinct ts tt os ot := by
    match s, t, ts, tt, os, ot with
    | .continuation, .continuation, _, _, _, _ => exact absurd rfl distinct
    | .continuation, .resumed _ _, _, tt, _, ot => exact .inr (.armed member (.entry tt.1 ot))
    | .resumed _ _, .continuation, ts, _, os, _ => exact .inl (.armed member (.entry ts.1 os))
    | .resumed visit n, .resumed other m, ts, tt, os, _ =>
      obtain ⟨armed, rfl⟩ := ts
      obtain ⟨armed', rfl⟩ := tt
      have same : visit ≠ other := fun h => distinct (by rw [h])
      refine .inl (.armed member ?_)
      simp only [armArms, rivalArm]
      rw [crossing.comm other visit]
      exact .rivals armed armed' same os (crossing.parted visit other)
    | .flow _, _, ts, _, _, _ | .child _, _, ts, _, _, _ | .index _, _, ts, _, _, _ => exact ts.elim
    | .continuation, .flow _, _, tt, _, _ | .continuation, .child _, _, tt, _, _ | .continuation, .index _, _, tt, _, _
    | .resumed _ _, .flow _, _, tt, _, _ | .resumed _ _, .child _, _, tt, _, _ | .resumed _ _, .index _, _, tt, _, _ =>
      exact tt.elim

/-! ## rejoined -/

/-- A continuation one round of joins fires, numbered by its parked occurrence: an Inclusive join's, one past the first
needing a holder telling the occurrences apart (`JoinHolder`), or that of the Parallel join `beside` fired with them. One
Parallel join per fan-out instance: two Parallel joins are no `rejoined` pair, since each fires in the closure of its last
arrival, whose fan-out pairs them. -/
def rejoinTags (program : Program) (beside : Option ElementId) : Tag → Prop
  | .resumed (.completes join) occurrence => join ∈ program.elements ∧
      ((InclusiveJoin join ∧ (occurrence = 0 ∨ ∃ holder, JoinHolder program join holder)) ∨
        (ParallelJoin join ∧ beside = some join.header.id ∧ occurrence = 0))
  | _ => False

open Classical in
noncomputable def rejoinArms (program : Program) : Tag → Tag → Account
  | .resumed (.completes join) _, .resumed (.completes other) _ =>
    if join = other then joinAgain program join
    else (continuationOf program join).account program
  | _, _ => Account.none

/-- Two distinct joins sharing one identifier, which admission's unique identifiers exclude. -/
def rejoinOrdered : Tag → Tag → Prop
  | .resumed (.completes join) _, .resumed (.completes other) _ => join ≠ other ∧ join.header.id = other.header.id
  | _, _ => False

/-- **The round's pairing lemma**: the continuations of two Inclusive joins one round fires, of an
Inclusive join and the Parallel join `beside`, and two occurrences of one Inclusive join two holder occurrences park,
are `Concurrent .rejoined` pairs. -/
noncomputable def rejoinFan (program : Program) (beside : Option ElementId) : FanOut program where
  mechanism := .rejoined
  tags := rejoinTags program beside
  arm := rejoinArms program
  ordered := rejoinOrdered
  pairs s t distinct ts tt os _ := by
    match s, t, ts, tt, os with
    | .resumed (.completes join) n, .resumed (.completes other) m, ⟨own, kind⟩, ⟨other', kind'⟩, os =>
      simp only [rejoinArms]
      by_cases same : join = other
      · subst same
        have apart : n ≠ m := fun h => distinct (by rw [h])
        refine .inl ?_
        simp only [↓reduceIte]
        -- One of the two is an Inclusive occurrence past the first, whose tag needs the holder telling them apart.
        obtain ⟨inclusive, holder, held⟩ : InclusiveJoin join ∧ ∃ holder, JoinHolder program join holder := by
          rcases kind with ⟨inclusive, rfl | held⟩ | ⟨_, _, rfl⟩
          · rcases kind' with ⟨_, rfl | held⟩ | ⟨_, _, rfl⟩
            · exact absurd rfl apart
            · exact ⟨inclusive, held⟩
            · exact absurd rfl apart
          · exact ⟨inclusive, held⟩
          · rcases kind' with ⟨inclusive, rfl | held⟩ | ⟨_, _, rfl⟩
            · exact absurd rfl apart
            · exact ⟨inclusive, held⟩
            · exact absurd rfl apart
        exact .rejoinedItself own inclusive held
      · simp only [same, Ne.symm same, ↓reduceIte]
        have ids : join.header.id ≠ other.header.id := fun h => os ⟨same, h⟩
        rcases kind with ⟨inclusive, _⟩ | ⟨parallel, near, _⟩
        · exact .inl (.rejoined own other' inclusive (kind'.imp And.left And.left) ids)
        · rcases kind' with ⟨inclusive', _⟩ | ⟨_, near', _⟩
          · exact .inr (.rejoined other' own inclusive' (.inr parallel) (Ne.symm ids))
          · exact absurd (Option.some.inj (near.symm.trans near')) ids
    | .resumed (.enters _) _, _, ts, _, _ | .resumed (.fires _) _, _, ts, _, _ | .resumed (.passes _) _, _, ts, _, _
    | .resumed (.released _) _, _, ts, _, _
    | .flow _, _, ts, _, _ | .child _, _, ts, _, _ | .index _, _, ts, _, _ | .continuation, _, ts, _, _ => exact ts.elim
    | .resumed (.completes _) _, .resumed (.enters _) _, _, tt, _
    | .resumed (.completes _) _, .resumed (.fires _) _, _, tt, _
    | .resumed (.completes _) _, .resumed (.passes _) _, _, tt, _
    | .resumed (.completes _) _, .resumed (.released _) _, _, tt, _
    | .resumed (.completes _) _, .flow _, _, tt, _ | .resumed (.completes _) _, .child _, _, tt, _
    | .resumed (.completes _) _, .index _, _, tt, _ | .resumed (.completes _) _, .continuation, _, tt, _ => exact tt.elim

end Kernel.Proofs.Concurrency.Ghost

namespace Kernel.Proofs.Concurrency.Paired

open Kernel Kernel.Laws.Flow Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Ghost Kernel.Proofs.Concurrency.Bridge

/-- A unit of work one closure holds: a queued signal or token by its key, a scope occurrence's idle check, a parked
arrival by its occurrence, which no unit runs alone (`itemOf`). -/
inductive Item where
  | signal (key : UnitKey)
  | token (key : UnitKey)
  | idle (scope : ScopeOccurrenceId)
  | parked (occurrence : OccurrenceId)

/-- The items `state` holds. -/
def Live (state : State) : Item → Prop
  | .signal key => ∃ signal, state.queuedSignals[key]? = some signal
  | .token key => ∃ token, state.queuedTokens[key]? = some token
  | .idle scope => ∃ checked ∈ Step.idleChecks state, checked.id = scope
  | .parked occurrence => ∃ waiting ∈ state.slots.parked, waiting.occurrence = occurrence

/-- The item a unit of the closure relation runs: none for the round of the joins ready at rest and the instance's
completion. -/
def itemOf : ClosureUnit → Option Item
  | .signal key => some (.signal key)
  | .token key => some (.token key)
  | .idle scope => some (.idle scope)
  | .round | .finish => none

theorem itemOf_signal (key : UnitKey) : itemOf (.signal key) = some (.signal key) := rfl

theorem itemOf_token (key : UnitKey) : itemOf (.token key) = some (.token key) := rfl

/-- **The item a unit enabled on `state` runs is live there.** -/
theorem live_of_fire {hooks : Hooks} {ctx : Ctx} {d : Option UnitKey} {unit : ClosureUnit} {state : State}
    {outcome : Except Failure (List UnitKey × State)} {item : Item} (fired : fire hooks ctx d unit state = some outcome)
    (named : itemOf unit = some item) : Live state item := by
  cases unit with
  | round => cases named
  | finish => cases named
  | signal key =>
    cases named
    dsimp only [fire] at fired
    obtain ⟨e, found, _⟩ := Option.map_eq_some_iff.mp fired
    have listed := Laws.Step.mem_enabledUnits (List.mem_of_find?_eq_some found)
    have names := List.find?_some found
    cases e with
    | signal other next _ =>
      simp only [ClosureUnit.names, beq_iff_eq] at names
      subst names
      exact ⟨next, listed⟩
    | token => simp [ClosureUnit.names] at names
    | idle => simp [ClosureUnit.names] at names
  | token key =>
    cases named
    dsimp only [fire] at fired
    obtain ⟨e, found, _⟩ := Option.map_eq_some_iff.mp fired
    have listed := Laws.Step.mem_enabledUnits (List.mem_of_find?_eq_some found)
    have names := List.find?_some found
    cases e with
    | token other token =>
      simp only [ClosureUnit.names, beq_iff_eq] at names
      subst names
      exact ⟨token, listed.1⟩
    | signal => simp [ClosureUnit.names] at names
    | idle => simp [ClosureUnit.names] at names
  | idle scope =>
    cases named
    dsimp only [fire] at fired
    obtain ⟨e, found, _⟩ := Option.map_eq_some_iff.mp fired
    have listed := Laws.Step.mem_enabledUnits (List.mem_of_find?_eq_some found)
    have names := List.find?_some found
    cases e with
    | idle checked =>
      simp only [ClosureUnit.names, beq_iff_eq] at names
      exact ⟨checked, listed, names.symm⟩
    | signal => simp [ClosureUnit.names] at names
    | token => simp [ClosureUnit.names] at names


/-- A body's finish root or a compensation run's readiness root (`UnitKey.finishUnit?`, `UnitKey.readyUnit?`), where
DC30 keys a signal the closure queues in whichever unit completes the group last. -/
def GroupKey (key : UnitKey) : Prop :=
  (key.path = [] ∧ ((∃ scope element ordinal, key.root = .finish scope element ordinal) ∨
    ∃ scope trigger ordinal, key.root = .ready scope trigger ordinal)) ∨
  (∃ index ordinal rest, key.path = .finish index ordinal :: rest) ∨
    ∃ index ordinal rest, key.path = .ready index ordinal :: rest

/-- What a signal's or a token's birth in a token's drain keeps for the idle gate's cascade (`Idle.GroupDrains`): every
idle check live before it survives it, and it re-roots a signal only at a group key. It constrains `Birth`'s `born` and
`rerooted` of idle checks and `rerooted` of signals, never `keep`: a run may cut a born item's lineage, as one that
leaves a Scope idle does for its idle check, since a split's branch walk stops below the Scope (`Laws.Flow.branch`). -/
structure Keeps {program : Program} (birth : Birth program Item) (live : Item → Prop) : Prop where
  idles : ∀ scope, live (.idle scope) → birth.Survives (.idle scope)
  signals : ∀ key, birth.rerooted (.signal key) → GroupKey key

/-- The items the ghost tracks: every live item but a parked arrival, which no unit runs alone: its join fires in a round,
once nothing active is live (`quiet_of_rest`). A birth may still give a parked arrival a lineage, for the round to read
(`Rule.rest`). -/
def Active (state : State) : Item → Prop
  | .parked _ => False
  | x => Live state x

/-- A ghost: the lineages of each item. -/
abbrev Lineage (program : Program) := Item → List (Branch program) → Prop

/-- **K5b's one ghost choice for a closure**: the lineages at its start, the ghost `Birth` each committed unit run with
an item is (from the draining batch, the unit, the states before and after, and the lineages before), and the lineages a
unit that runs no item leaves, a round of joins or the instance's completion. Fixed once, so every premise reads the same
derived ghost. -/
structure Rule (program : Program) where
  start : State → Lineage program
  birth : Option UnitKey → ClosureUnit → State → State → Lineage program → Birth program Item
  rest : ClosureUnit → State → State → Lineage program → Lineage program

/-- The lineages after a unit run: an item's birth from the lineages before, or what the rule gives where the unit runs
none. -/
def Rule.next {program : Program} (rule : Rule program) (d : Option UnitKey) (unit : ClosureUnit) (state after : State)
    (g : Lineage program) : Lineage program :=
  match itemOf unit with
  | some parent => (rule.birth d unit state after g).lineage g parent
  | none => rule.rest unit state after g

/-- **The closure relation carrying the ghost the rule derives along it**: `Reaches` with the lineages `Rule.next`
gives each state. -/
inductive Derived (hooks : Hooks) (ctx : Ctx) (rule : Rule ctx.program) :
    Option UnitKey → Step.RunLog → State → Lineage ctx.program → Option UnitKey → Step.RunLog → State →
      Lineage ctx.program → Prop where
  | refl (draining : Option UnitKey) (log : Step.RunLog) (state : State) (g : Lineage ctx.program) :
      Derived hooks ctx rule draining log state g draining log state g
  | step {draining draining' : Option UnitKey} {log log' : Step.RunLog} {unit : ClosureUnit} {keys : List UnitKey}
      {state middle after : State} {g g' : Lineage ctx.program} :
      state.status = .running → fire hooks ctx draining unit state = some (.ok (keys, middle)) →
      Derived hooks ctx rule unit.draining (recorded log keys) middle (rule.next draining unit state middle g) draining'
        log' after g' →
      Derived hooks ctx rule draining log state g draining' log' after g'

variable {hooks : Hooks} {ctx : Ctx} {rule : Rule ctx.program}

theorem Derived.reaches {d d' : Option UnitKey} {log log' : Step.RunLog} {s s' : State} {g g' : Lineage ctx.program}
    (derived : Derived hooks ctx rule d log s g d' log' s' g') : Reaches hooks ctx d log s d' log' s' := by
  induction derived with
  | refl => exact .refl _ _ _
  | step running fired _ ih => exact .step running fired ih

/-- **Every run of the closure relation carries the derived ghost**: the lineages are a function of the run. -/
theorem derived_of_reaches {d d' : Option UnitKey} {log log' : Step.RunLog} {s s' : State}
    (reach : Reaches hooks ctx d log s d' log' s') (g : Lineage ctx.program) :
    ∃ g', Derived hooks ctx rule d log s g d' log' s' g' := by
  induction reach generalizing g with
  | refl => exact ⟨g, .refl _ _ _ _⟩
  | step running fired _ ih =>
    obtain ⟨g', rest⟩ := ih (rule.next _ _ _ _ g)
    exact ⟨g', .step running fired rest⟩

/-- A derivation extended by one more unit run. -/
theorem Derived.snoc {d d' : Option UnitKey} {log log' : Step.RunLog} {s s' after : State} {g g' : Lineage ctx.program}
    {unit : ClosureUnit} {keys : List UnitKey} (derived : Derived hooks ctx rule d log s g d' log' s' g')
    (running : s'.status = .running) (fired : fire hooks ctx d' unit s' = some (.ok (keys, after))) :
    Derived hooks ctx rule d log s g unit.draining (recorded log' keys) after (rule.next d' unit s' after g') := by
  induction derived with
  | refl => exact .step running fired (.refl _ _ _ _)
  | step running' fired' _ ih => exact .step running' fired' (ih running fired)

/-- **The ghost at a closure's start** (K5b, per input kind; review F5): where an attempted input's closure begins
(`OpensAttempt`), the active items part under the rule's start lineages. A committed state queues no token or signal
(`Laws.State.Committed`) and holds no enabled idle check, since its closure stopped, so the active items at the start are
the input micro-step's births alone, and nothing is carried across commits: a parked arrival, which persists, carries no
lineage (`Active`), and compaction renames no lineage. -/
structure StartHolds (ctx : Ctx) (cover : State → Account → Item → Prop) (rule : Rule ctx.program) (start : State) :
    Prop where
  holds : Holds ctx.program (Active start) (cover start) (rule.start start)

/-- **The ghost's step obligations, over the derived ghost** (K5b, per unit kind of `fire` and per `Hooks` field of the
hooks the kind runs): at every state derived from the closure's start, each committed unit run on an item is the rule's
birth, valid from the derived lineages, and a unit that runs none, which runs only once nothing active is live
(`quiet_of_rest`), leaves the invariant holding under the lineages the rule gives. A `Birth.Valid`'s `kept` clause is
#163's provenance obligation (`Birth.Provenance`), met by every birth by `Birth.provenance_whole`.

For a round, `rests` parts the items the firings of its joins queued: those of one join as its outflow's fan-out does, and
those of two joins at two siblings whose accounts cover them, per join kind, carrying no lineage across commits:
- two Parallel joins through the lineages of their arrivals parked in the closure: a commit holds no ready Parallel join,
  since a round fires it once nothing else is enabled (`fire`, `Complete`), and only a park fills one, so each holds an
  arrival parked in the closure, which the rule's births may give every arrival of its slot, parked arrivals lying outside
  `Active`. An arrival of a closed block left parked once its join fired (#163) is paired here too;
- a pair holding an Inclusive join through the fan-out of the round's joins (`Ghost.rejoinFan`), since the state that
  activates an Inclusive join need hold no arrival of it: two Inclusive joins through `rejoined`, the identifiers distinct
  by admission, one join in two scope occurrences through `rejoinedItself`, and an Inclusive join and the Parallel join
  beside it through `rejoined`'s Parallel half.

**Risk, costly if it materializes:** an Inclusive join parked in two scope occurrences of a holder `Laws.Flow.JoinHolder`
misses has no `rejoined` pair, and would bring back a history-carrying ghost: lineages carried over committed states, a
birth per input and a compaction renaming lemma (review F5, estimated 8–20 h, unmeasured). What the idle gate's cascade
reads beyond it, in a token's drain only, is `Idle.GroupDrains`. -/
structure Steps (hooks : Hooks) (ctx : Ctx) (cover : State → Account → Item → Prop) (rule : Rule ctx.program)
    (log : Step.RunLog) (start : State) : Prop where
  births : ∀ d log' state g unit keys after parent,
    Derived hooks ctx rule none log start (rule.start start) d log' state g → state.status = .running →
    fire hooks ctx d unit state = some (.ok (keys, after)) → itemOf unit = some parent →
    Holds ctx.program (Active state) (cover state) g →
    (rule.birth d unit state after g).Valid (Active state) (Active after) (cover state) (cover after) g parent
  rests : ∀ d log' state g unit keys after,
    Derived hooks ctx rule none log start (rule.start start) d log' state g → state.status = .running →
    fire hooks ctx d unit state = some (.ok (keys, after)) → itemOf unit = none →
    Holds ctx.program (Active state) (cover state) g →
    Holds ctx.program (Active after) (cover after) (rule.rest unit state after g)

variable {cover : State → Account → Item → Prop}

/-- **The ghost invariant at every derived state** (KD8's derivation-derived ghost), of the lineages the derivation
carries, from the closure's start. -/
theorem holds_derived {log : Step.RunLog} {start : State} (steps : Steps hooks ctx cover rule log start)
    (started : StartHolds ctx cover rule start) {d : Option UnitKey} {log' : Step.RunLog} {state : State}
    {g : Lineage ctx.program} (derived : Derived hooks ctx rule none log start (rule.start start) d log' state g) :
    Holds ctx.program (Active state) (cover state) g := by
  suffices ∀ {d1 log1 s1 g1}, Derived hooks ctx rule none log start (rule.start start) d1 log1 s1 g1 →
      Holds ctx.program (Active s1) (cover s1) g1 →
      ∀ {d2 log2 s2 g2}, Derived hooks ctx rule d1 log1 s1 g1 d2 log2 s2 g2 →
      Holds ctx.program (Active s2) (cover s2) g2 from this (.refl _ _ _ _) started.holds derived
  intro d1 log1 s1 g1 pre h1 d2 log2 s2 g2 suffix
  induction suffix with
  | refl => exact h1
  | @step _ _ _ _ unit _ state _ _ _ _ running fired _ ih =>
    apply ih (pre.snoc running fired)
    unfold Rule.next
    cases named : itemOf unit with
    | none => exact steps.rests _ _ _ _ _ _ _ pre running fired named h1
    | some parent => exact (steps.births _ _ _ _ _ _ _ _ pre running fired named h1).carries h1

/-- A unit enabled on `state` runs the item `x`. -/
def Enabled (hooks : Hooks) (ctx : Ctx) (d : Option UnitKey) (state : State) (x : Item) : Prop :=
  ∃ unit outcome, fire hooks ctx d unit state = some outcome ∧ itemOf unit = some x

theorem live_of_enabled {d : Option UnitKey} {state : State} {x : Item}
    (enabled : Enabled hooks ctx d state x) : Live state x := by
  obtain ⟨_, _, fired, named⟩ := enabled
  exact live_of_fire fired named

/-- Two units enabled together on `state` that run distinct items. -/
def Together (hooks : Hooks) (ctx : Ctx) (d : Option UnitKey) (state : State) (x y : Item) : Prop :=
  x ≠ y ∧ Enabled hooks ctx d state x ∧ Enabled hooks ctx d state y

/-! ## A round and the completion run only where nothing active is live -/

/-- Nothing active is live where nothing is enabled. -/
theorem quiet_of_empty {d : Option UnitKey} {s : State}
    (empty : (Step.enabledUnits s d (Step.idleChecks s)).isEmpty = true) (x : Item) : ¬ Active s x := by
  intro active
  cases x with
  | parked => exact active
  | signal key =>
    obtain ⟨_, queued⟩ := active
    rw [Laws.Step.unsignalled_of_empty empty key] at queued
    cases queued
  | token key =>
    obtain ⟨token, queued⟩ := active
    rw [Laws.Step.enabledUnits_eq] at empty
    unfold Laws.Step.enabledTail at empty
    cases signals : Laws.Step.signalsOf (Laws.Step.headsOf s) with
    | cons e rest =>
      rw [signals] at empty
      split at empty <;> simp_all
    | nil =>
      rw [signals] at empty
      have listed := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr queued
      cases d <;> simp_all [Option.bind, List.isEmpty_iff]
  | idle scope =>
    obtain ⟨checked, listed, _⟩ := active
    rw [Laws.Step.enabledUnits_eq] at empty
    unfold Laws.Step.enabledTail at empty
    cases signals : Laws.Step.signalsOf (Laws.Step.headsOf s) with
    | cons e rest =>
      rw [signals] at empty
      split at empty <;> simp_all
    | nil =>
      rw [signals] at empty
      cases d <;> simp_all [Option.bind, List.isEmpty_iff]

/-- **A unit that runs no item runs only where nothing active is live**: `fire` fires a round and completes the instance
only once no unit is enabled. -/
theorem quiet_of_rest {d : Option UnitKey} {s : State} {unit : ClosureUnit}
    {outcome : Except Failure (List UnitKey × State)} (fired : fire hooks ctx d unit s = some outcome)
    (none_ : itemOf unit = none) (x : Item) : ¬ Active s x := by
  refine quiet_of_empty (d := d) ?_ x
  by_cases empty : (Step.enabledUnits s d (Step.idleChecks s)).isEmpty = true
  · exact empty
  · cases unit with
    | round | finish => simp [fire, empty] at fired
    | signal | token | idle => cases none_

/-! ## L0's pairing, over the active items -/

/-- **The pairs a fan-out orders never run together** (K5b): two items enabled together at a state derived from the
closure's start never part, in the derived lineages, at siblings their fan-out orders. -/
def Unordered (hooks : Hooks) (ctx : Ctx) (rule : Rule ctx.program) (log : Step.RunLog) (start : State) : Prop :=
  ∀ d log' state g x y lx ly (a b : Branch ctx.program),
    Derived hooks ctx rule none log start (rule.start start) d log' state g →
    Together hooks ctx d state x y → g x lx → g y ly → Parts lx ly a b → ¬ a.Ordered b

/-- **P6's provenance-pairing lemma** (L0): two active items enabled together at a state the closure relation reaches
from the closure's start part at two siblings of one fan-out, whose accounts against each other cover them, a
`Concurrent` pair of the fan-out's mechanism, in one orientation. No unit runs a parked arrival alone (`itemOf`), so every
two items enabled together are active. -/
theorem paired_enabled {log : Step.RunLog} {start : State} (steps : Steps hooks ctx cover rule log start)
    (started : StartHolds ctx cover rule start) (unordered : Unordered hooks ctx rule log start)
    {d : Option UnitKey} {log' : Step.RunLog} {state : State} (reach : Reaches hooks ctx none log start d log' state)
    {x y : Item} (together : Together hooks ctx d state x y) (activeX : Active state x)
    (activeY : Active state y) :
    ∃ a b : Branch ctx.program, (cover state (a.against b) x ∧ cover state (b.against a) y) ∧
      (Concurrent ctx.program a.fan.mechanism (a.against b) (b.against a) ∨
        Concurrent ctx.program a.fan.mechanism (b.against a) (a.against b)) := by
  obtain ⟨g, derived⟩ := derived_of_reaches (rule := rule) reach (rule.start start)
  obtain ⟨parting⟩ := (holds_derived steps started derived).parted x y activeX activeY together.1
  exact ⟨parting.a, parting.b, ⟨parting.coverLeft, parting.coverRight⟩,
    parting.paired (unordered _ _ _ _ _ _ _ _ _ _ derived together parting.inLeft parting.inRight parting.parts)⟩

/-- The `exposed` half of the `withdraws` bridge for every pair of active items at a state derived from the closure's
start (K5b, from the scope tree's agreement with the IL nesting, `Removal.removes_of_run`): for two items whose derived
lineages part at siblings `a` and `b` their fan-out leaves unordered, a removal the first makes within a region its
account against `b` withdraws reaches the second's work only at an element the second's account exposes. It is read of
active items, not of units enabled together, since a signal drain runs while the idle check it is held against is live
but not enabled (`Idle.idle_drains`); and only of unordered siblings, whose accounts are a `Concurrent` pair, since
`FanOut` leaves an ordered pair's accounts free and `Sound` bounds no account's `exposed`, so an ordered parting exposing
nothing would falsify it where one item removes the other's work: the Error End of a Sub-Process an interrupting Error
boundary catches queues its completion before its raise (`Feature.Propagation.arriveThrow`), and once the completion
has run the Sub-Process's idle check is live beside the raise that removes it. -/
def ExposedPairs (hooks : Hooks) (ctx : Ctx) (bounded : State → Region → (Place → Prop) → Prop)
    (effect : State → Item → Effect) (rule : Rule ctx.program) (log : Step.RunLog) (start : State) : Prop :=
  ∀ d log' state g x y lx ly (a b : Branch ctx.program),
    Derived hooks ctx rule none log start (rule.start start) d log' state g →
    x ≠ y → Active state x → Active state y → g x lx → g y ly → Parts lx ly a b → ¬ a.Ordered b →
    ExposedApart ctx.program (bounded state) (a.against b) (b.against a) (effect state x) (effect state y)

/-- **The diamond's premise for every pair of active units enabled together** (KD8): under `Laws.Flow.Apart`, when each
item's cover is K5b's footprint-soundness bound of its run-time effect, read at the state through `bounded`, and the
pair meets `ExposedPairs`, what two active units enabled together at a reachable state do meets `Apart'`, through the
`Account` bridges. -/
theorem apart'_enabled {bounded : State → Region → (Place → Prop) → Prop} {effect : State → Item → Effect}
    {log : Step.RunLog} {start : State}
    (steps : Steps hooks ctx (fun state account item => Sound ctx.program (bounded state) account (effect state item))
      rule log start)
    (apart : Apart ctx.program)
    (started : StartHolds ctx (fun state account item => Sound ctx.program (bounded state) account (effect state item))
      rule start)
    (unordered : Unordered hooks ctx rule log start) (exposed : ExposedPairs hooks ctx bounded effect rule log start)
    {d : Option UnitKey} {log' : Step.RunLog} {state : State} (reach : Reaches hooks ctx none log start d log' state)
    {x y : Item} (together : Together hooks ctx d state x y) (activeX : Active state x)
    (activeY : Active state y) : Apart' (effect state x) (effect state y) := by
  obtain ⟨g, derived⟩ := derived_of_reaches (rule := rule) reach (rule.start start)
  obtain ⟨parting⟩ := (holds_derived steps started derived).parted x y activeX activeY together.1
  have free := unordered _ _ _ _ _ _ _ _ _ _ derived together parting.inLeft parting.inRight parting.parts
  have forth := exposed _ _ _ _ _ _ _ _ _ _ derived together.1 activeX activeY parting.inLeft parting.inRight
    parting.parts free
  have back := exposed _ _ _ _ _ _ _ _ _ _ derived (Ne.symm together.1) activeY activeX parting.inRight parting.inLeft
    parting.parts.symm (parting.parts.sibling.unordered free)
  rcases parting.paired free with forward | backward
  · exact apart'_of_concurrent apart forward parting.coverLeft parting.coverRight forth back
  · exact (apart'_of_concurrent apart backward parting.coverRight parting.coverLeft back forth).symm

/-! ## Across batches (M1)

While one batch drains, only its next signal is enabled (`Step.enabledUnits`), so a schedule that runs another batch
first exchanges two whole drains, never two enabled units: every signal of the one meets every signal of the other while
both sit queued, neither enabled. The diamond at batch granularity therefore needs the premise for two queued signals of
distinct batches. A descendant one of them queues later is live only once queued, where this reads it again: under
its queuer's own key it lies in a batch apart from every ungrouped signal queued before (`tail_apart`), so that hidden
tail needs no premise of its own. A group root (`Step.groupKey?`) instead joins the batch of the unit that issued its
body or trigger (`Step.batchOf`), after that batch's ungrouped signals in breadth order, so two group roots of one
issuer that two units queue are one batch's pair, which `Batched` does not read. -/

/-- Two signals queued on `state` in distinct batches (`Step.batchOf`), enabled or not. -/
def Batched (state : State) (x y : Item) : Prop :=
  ∃ kx ky, x = .signal kx ∧ y = .signal ky ∧ Live state x ∧ Live state y ∧ Step.batchOf kx ≠ Step.batchOf ky

theorem Batched.distinct {state : State} {x y : Item} (batched : Batched state x y) : x ≠ y := by
  obtain ⟨kx, ky, rfl, rfl, -, -, apart⟩ := batched
  intro same
  cases same
  exact apart rfl

theorem Batched.active {state : State} {x y : Item} (batched : Batched state x y) : Active state x ∧ Active state y := by
  obtain ⟨kx, ky, rfl, rfl, liveX, liveY, -⟩ := batched
  exact ⟨liveX, liveY⟩

/-- **A hidden tail keyed under its queuer lies in a batch of its own** (M1): a signal a unit queues under its own key
(`State.queueBatch`) is in a batch apart from every ungrouped signal queued before that unit ran, since the unit had
not run (`Laws.Step.microStep_ok`) and every ungrouped signal's batch had (`Laws.State.QueuesKeyed`). -/
theorem tail_apart {unit batch key : UnitKey} {next : Signal} {s after : State} (keyed : Laws.State.QueuesKeyed s)
    (ran : Step.runEnabled hooks ctx (.signal unit next batch) s = .ok (key, after)) {other : UnitKey} {i p : Nat}
    (queued : other.signalUnit i ∈ s.queuedSignals) :
    Step.batchOf (unit.signalUnit p) ≠ Step.batchOf (other.signalUnit i) := by
  obtain ⟨-, stepped⟩ := Laws.Step.runEnabled_signal ran
  obtain ⟨fresh, unseeded, -⟩ := Laws.Step.microStep_ok stepped
  rw [Laws.Step.batchOf_signalUnit, Laws.Step.batchOf_signalUnit]
  intro same
  subst same
  rcases keyed.2.1 unit i queued with journalled | seed
  · dsimp only at fresh
    rw [journalled] at fresh
    cases fresh
  · exact unseeded seed

/-- **The pairs a fan-out orders are never queued in two batches at once** (K5b, M1): two signals queued in distinct
batches at a state derived from the closure's start never part, in the derived lineages, at siblings their fan-out
orders. It is `Unordered` read of queued signals instead of enabled units; what discharges it is the rule's own: the
signals one micro-step queues share one batch but for a group root (`Step.conclude`), whose signal the rule re-roots
(`Keeps.signals`). -/
def CrossUnordered (hooks : Hooks) (ctx : Ctx) (rule : Rule ctx.program) (log : Step.RunLog) (start : State) : Prop :=
  ∀ d log' state g x y lx ly (a b : Branch ctx.program),
    Derived hooks ctx rule none log start (rule.start start) d log' state g →
    Batched state x y → g x lx → g y ly → Parts lx ly a b → ¬ a.Ordered b

/-- **The diamond's premise for two signals queued in distinct batches** (K5b, M1): `apart'_enabled` read of queued
signals, with `CrossUnordered` for `Unordered`; `ExposedPairs` and the step obligations already range over every
active item. -/
theorem apart'_batched {bounded : State → Region → (Place → Prop) → Prop} {effect : State → Item → Effect}
    {log : Step.RunLog} {start : State}
    (steps : Steps hooks ctx (fun state account item => Sound ctx.program (bounded state) account (effect state item))
      rule log start)
    (apart : Apart ctx.program)
    (started : StartHolds ctx (fun state account item => Sound ctx.program (bounded state) account (effect state item))
      rule start)
    (unordered : CrossUnordered hooks ctx rule log start) (exposed : ExposedPairs hooks ctx bounded effect rule log start)
    {d : Option UnitKey} {log' : Step.RunLog} {state : State} (reach : Reaches hooks ctx none log start d log' state)
    {x y : Item} (batched : Batched state x y) : Apart' (effect state x) (effect state y) := by
  obtain ⟨g, derived⟩ := derived_of_reaches (rule := rule) reach (rule.start start)
  obtain ⟨activeX, activeY⟩ := batched.active
  obtain ⟨parting⟩ := (holds_derived steps started derived).parted x y activeX activeY batched.distinct
  have free := unordered _ _ _ _ _ _ _ _ _ _ derived batched parting.inLeft parting.inRight parting.parts
  have forth := exposed _ _ _ _ _ _ _ _ _ _ derived batched.distinct activeX activeY parting.inLeft parting.inRight
    parting.parts free
  have back := exposed _ _ _ _ _ _ _ _ _ _ derived (Ne.symm batched.distinct) activeY activeX parting.inRight
    parting.inLeft parting.parts.symm (parting.parts.sibling.unordered free)
  rcases parting.paired free with forward | backward
  · exact apart'_of_concurrent apart forward parting.coverLeft parting.coverRight forth back
  · exact (apart'_of_concurrent apart backward parting.coverRight parting.coverLeft back forth).symm

/-! ## Witnesses: a degenerate ghost refutes only itself, and `Unordered` is satisfiable

The review's probe (F1) refuted the earlier form, quantified over every lineage satisfying `Holds`, at every state where
two units run together: a fan-out ordering every pair, with the account naming everything, parts any two items. Over
the derived ghost that lineage enters only as a rule, the prover's own choice, and fails `Unordered` itself. -/

/-- The account naming everything. -/
def Account.full : Account :=
  { footprint := fun _ => True, withdraws := fun _ => True, opens := fun _ => True, uses := fun _ => True,
    ends := fun _ => True, exposed := fun _ => True }

/-- A fan-out ordering every pair, so its `pairs` holds vacuously. -/
def orderedFan (program : Program) : FanOut program where
  mechanism := .split
  tags := fun _ => True
  arm := fun _ _ => Account.full
  ordered := fun _ _ => True
  pairs := fun _ _ _ _ _ ordered _ => absurd trivial ordered

/-- The branch `n` of `orderedFan`. -/
def orderedBranch (program : Program) (n : Nat) : Branch program :=
  { fan := orderedFan program, origin := .ofRoot .seed, tag := .index n, queued := trivial }

/-- Every item has both one-branch lineages through `orderedFan`. -/
def degenerateLineage (program : Program) : Lineage program :=
  fun _ l => l = [orderedBranch program 0] ∨ l = [orderedBranch program 1]

theorem degenerateLineage_both (program : Program) (x : Item) :
    degenerateLineage program x [orderedBranch program 0] ∧ degenerateLineage program x [orderedBranch program 1] :=
  ⟨.inl rfl, .inr rfl⟩

/-- The two one-branch lineages part at their only branches. -/
theorem ordered_parts (program : Program) :
    Parts [orderedBranch program 0] [orderedBranch program 1] (orderedBranch program 0) (orderedBranch program 1) :=
  ⟨⟨rfl, rfl, by simp [orderedBranch]⟩, [], ⟨[], rfl⟩, [], rfl⟩

/-- The probe's lineage as a rule: start on it, and re-root every item onto it at every step. -/
def degenerate (program : Program) : Rule program where
  start _ := degenerateLineage program
  birth _ _ _ _ _ := ⟨fun _ => False, fun _ _ => 0, fun _ => [], fun _ => True, degenerateLineage program⟩
  rest _ _ _ _ := degenerateLineage program

theorem degenerate_next (d : Option UnitKey) (unit : ClosureUnit) (s a : State) (g : Lineage ctx.program) (x : Item) :
    (degenerate ctx.program).next d unit s a g x [orderedBranch ctx.program 0] ∧
      (degenerate ctx.program).next d unit s a g x [orderedBranch ctx.program 1] := by
  unfold Rule.next
  cases itemOf unit with
  | some parent => exact ⟨.inl ⟨trivial, .inl rfl⟩, .inl ⟨trivial, .inr rfl⟩⟩
  | none => exact ⟨.inl rfl, .inr rfl⟩

theorem degenerate_lineage {d d' : Option UnitKey} {log log' : Step.RunLog} {s s' : State} {g' : Lineage ctx.program}
    (derived : Derived hooks ctx (degenerate ctx.program) d log s (degenerateLineage ctx.program) d' log' s' g')
    (x : Item) : g' x [orderedBranch ctx.program 0] ∧ g' x [orderedBranch ctx.program 1] := by
  suffices ∀ {g}, (∀ x, g x [orderedBranch ctx.program 0] ∧ g x [orderedBranch ctx.program 1]) →
      ∀ {d d' log log' s s' g'}, Derived hooks ctx (degenerate ctx.program) d log s g d' log' s' g' →
      ∀ x, g' x [orderedBranch ctx.program 0] ∧ g' x [orderedBranch ctx.program 1] from
    this (degenerateLineage_both ctx.program) derived x
  intro g hg d d' log log' s s' g' derived
  induction derived with
  | refl => exact hg
  | step _ _ _ ih => exact ih fun x => degenerate_next _ _ _ _ _ x

/-- **The degenerate rule fails `Unordered`** wherever two units run together, so it discharges no premise set that
`paired_enabled` reads. -/
theorem degenerate_refutes {log : Step.RunLog} {start : State}
    (unordered : Unordered hooks ctx (degenerate ctx.program) log start) {d : Option UnitKey} {log' : Step.RunLog}
    {state : State} (reach : Reaches hooks ctx none log start d log' state) {x y : Item}
    (together : Together hooks ctx d state x y) : False := by
  obtain ⟨g, derived⟩ := derived_of_reaches (rule := degenerate ctx.program) reach (degenerateLineage ctx.program)
  exact unordered _ _ _ _ x y [orderedBranch ctx.program 0] [orderedBranch ctx.program 1] (orderedBranch ctx.program 0)
    (orderedBranch ctx.program 1) derived together (degenerate_lineage derived x).1 (degenerate_lineage derived y).2
    (ordered_parts ctx.program) (.inl trivial)

/-- **`Unordered` is satisfiable**: it holds of every rule whose derived lineages run through fan-outs that order
nothing, whatever the closure does. -/
theorem unordered_of_free {log : Step.RunLog} {start : State}
    (free : ∀ d log' state g x l, Derived hooks ctx rule none log start (rule.start start) d log' state g → g x l →
      ∀ branch ∈ l, ∀ s t, ¬ branch.fan.ordered s t) : Unordered hooks ctx rule log start := by
  intro d log' state g x y lx ly a b derived _ inX _ parts ordered
  obtain ⟨common, ⟨rest, left⟩, _⟩ := parts.splits
  subst left
  rcases ordered with o | o <;> exact free _ _ _ _ _ _ derived inX a (by simp) _ _ o

end Kernel.Proofs.Concurrency.Paired
