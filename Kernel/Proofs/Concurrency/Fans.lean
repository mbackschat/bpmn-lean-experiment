module

public import Kernel.Proofs.Concurrency.Ghost

/-! # Proofs: one fan-out per queuing mechanism (KD8)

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
ordered or that cannot both exist. Nothing executable imports this module.
-/

@[expose] public section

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
/-- A resumption's path against a second open occurrence of its own subscription, which `batch`'s broadcast resumes: the
whole path when one anchor holds both (`itselfPath`), else in another occurrence of a holder (`itselfAt`). -/
noncomputable def twinArm (program : Program) (batch : Visit → Prop) (occurrences : Occurrences program) (visit : Visit)
    (n m : Nat) : Account :=
  if occurrences.together visit n m then itselfPath program batch visit else itselfAt program batch visit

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
    ((continuationOf program thrower).account program).startedBy program (SignalWake program thrower)
  | .resumed visit n, .resumed other m =>
    if visit = other then twinArm program (SignalWake program thrower) occurrences visit n m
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
    (member : thrower ∈ program.elements) (compensates : Compensates thrower) : FanOut program where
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
