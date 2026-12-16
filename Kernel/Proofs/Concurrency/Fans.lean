module

public import Kernel.Proofs.Concurrency.Ghost

/-! # Proofs: one fan-out per queuing mechanism (KD8)

The pairing lemmas of KD8 finding 3, one per `QueuingMechanism`, each over its own mechanism only (KD7's pairwise scan):
each builds the `Ghost.FanOut` of one mechanism instance, whose `pairs` field is the lemma, that two distinct unordered
branches are a `Laws.Flow.Concurrent` pair of that mechanism. The ghost core (`Ghost.Holds.paired`) reads the pair off
the branches two items part at, so nothing pairs two mechanisms.

The blocks a Parallel join closes (#163) enter through the branch accounts: a split's or a Scope entry's branches stop at
the join when one closes the block (`SplitClosing`, `EntryClosing`), and two resumptions anchored in distinct regions of
one block stop at its join (`Crossing`), so the closed twins `splitClosed`, `enteredClosed`, `SignalPair.ascendedClosed`,
`WritePair.rivalsClosed` and `ArmPair.rivalsClosed` are the pairs where a block closes, the open constructors where none
does. Which join closes a block is a parameter with its specification, chosen by whoever builds the fan-out (K5b's
per-hook obligations), so no choice function enters the accounts. The pairs a fan-out orders (`FanOut.ordered`) are those
`Concurrent` leaves out: a resumption whose first visit removes the thrower's continuation, the writer's entered children
or the entry's begun work (`Preempts`, `Clears`), two Conditional resumptions the input ranks (`Together`, `Contested`), two catchers of one raise,
two handler runs whose subjects are ordered or that cannot both exist. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Ghost

open Kernel Kernel.Laws.Flow

/-! ## Joins closing a block -/

/-- `closing` names a Parallel join closing the block a split from `source` begins, or no join closes one. -/
def SplitClosing (program : Program) (source : ElementId) : Option ElementId → Prop
  | some join => ∃ regions, SplitCloses program source join regions
  | none => ∀ join regions, ¬ SplitCloses program source join regions

/-- `closing` names a Parallel join closing the block an entry of `scope` begins, or no join closes one. -/
def EntryClosing (program : Program) (scope : Element) : Option ElementId → Prop
  | some join => ∃ regions, EntryCloses program scope join regions
  | none => ∀ join regions, ¬ EntryCloses program scope join regions

/-- `cross` names, for two resumptions, the join of a block whose distinct regions hold their anchors, the same join
either way round, or none when no block does. -/
structure Crossing (program : Program) (cross : Visit → Visit → Option ElementId) : Prop where
  comm : ∀ visit other, cross visit other = cross other visit
  closed : ∀ visit other join, cross visit other = some join → CrossRegion program visit other join
  open_ : ∀ visit other, cross visit other = none → ∀ join, ¬ CrossRegion program visit other join

/-! ## split -/

/-- A split's branch on `flow`: to the join closing its block when `closing` names one, else to its next wait. -/
def splitArm (program : Program) (source : ElementId) (closing : Option ElementId) (flow : FlowId) : Account :=
  match closing with
  | some join => (closedBranch program source join flow).account program
  | none => (branch program source flow).account program

def splitTags (program : Program) (source : ElementId) : Tag → Prop
  | .flow flow => Leaving program source flow
  | _ => False

def splitArms (program : Program) (source : ElementId) (closing : Option ElementId) : Tag → Tag → Account
  | .flow flow, _ => splitArm program source closing flow
  | _, _ => Account.none

/-- **The split's pairing lemma**: two flows leaving one split are a `Concurrent .split` pair, `splitClosed` when a join
closes the block it begins. -/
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
      refine .inl ?_
      cases closing with
      | none => exact .split member forks tt apart closes .paths
      | some join =>
        obtain ⟨regions, closes⟩ := closes
        exact .splitClosed member tt apart closes .paths
    | .child _, _, ts, _ | .resumed _ _, _, ts, _ | .index _, _, ts, _ | .continuation, _, ts, _ => exact ts.elim
    | .flow _, .child _, _, tt | .flow _, .resumed _ _, _, tt | .flow _, .index _, _, tt | .flow _, .continuation, _, tt =>
      exact tt.elim

/-! ## entered -/

def enteredTags (program : Program) (header : Header) : Tag → Prop
  | .child id => ∃ child, EnteredChildren program header.id child ∧ child.header.id = id ∧ program.element? id = some child
  | _ => False

/-- An entered child's path: to the join closing the entry's block when `closing` names one, else to its next wait. -/
def enteredArm (program : Program) (closing : Option ElementId) (child : Element) : Account :=
  match closing with
  | some join => (pathTo join (· = .enters child)).account program
  | none => (pathFrom (· = .enters child)).account program

def enteredArms (program : Program) (closing : Option ElementId) : Tag → Tag → Account
  | .child id, _ => ((program.element? id).map (enteredArm program closing)).getD Account.none
  | _, _ => Account.none

/-- **The entry's pairing lemma**: two children one entry of a Scope begins are a `Concurrent .entered` pair,
`enteredClosed` when a join closes the block the entry begins. -/
def enteredFan (program : Program) (scope : Element) (header : Header) (payload : ScopePayload)
    (member : scope ∈ program.elements) (isScope : scope.scope? = some (header, payload)) (closing : Option ElementId)
    (closes : EntryClosing program scope closing) : FanOut program where
  mechanism := .entered
  tags := enteredTags program header
  arm := enteredArms program closing
  ordered _ _ := False
  pairs s t distinct ts tt _ _ := by
    match s, t, ts, tt with
    | .child own, .child other, ts, tt =>
      obtain ⟨first, entered, rfl, found⟩ := ts
      obtain ⟨second, entered', rfl, found'⟩ := tt
      have apart : first.header.id ≠ second.header.id := fun h => distinct (by rw [h])
      refine .inl ?_
      simp only [enteredArms, found, found', Option.map_some, Option.getD_some]
      cases closing with
      | none => exact .entered member isScope entered entered' apart closes .paths
      | some join =>
        obtain ⟨regions, closes⟩ := closes
        exact .enteredClosed member isScope entered entered' apart closes .paths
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

/-- A resumption or the thrower's continuation of one Signal throw: one of a subscription's open occurrences numbered
past the first needs a holder telling the occurrences apart (`Holder`). -/
def signalTags (program : Program) (thrower : Element) : Tag → Prop
  | .continuation => True
  | .resumed visit occurrence => SignalWake program thrower visit ∧ (occurrence = 0 ∨ ∃ holder, Holder program visit holder)
  | _ => False

open Classical in
/-- A Signal resumption's path against another: against a second occurrence of itself `itselfAt`, against a resumption
anchored in another region of a block stopping at its join (`ascendingTo`), else ascending below the Scopes and Calls
the two share (`ascending`). -/
noncomputable def signalPairArm (program : Program) (cross : Visit → Visit → Option ElementId) (visit other : Visit) :
    Account :=
  if visit = other then itselfAt program visit
  else match cross visit other with
    | some join => (ascendingTo program join visit (Around program other)).account program
    | none => (ascending program visit (Around program other)).account program

noncomputable def signalArms (program : Program) (thrower : Element) (cross : Visit → Visit → Option ElementId) :
    Tag → Tag → Account
  | .continuation, _ => (continuationOf program thrower).account program
  | .resumed visit _, .resumed other _ => signalPairArm program cross visit other
  | .resumed visit _, _ => (ascending program visit (Encloses program thrower.header.id)).account program
  | _, _ => Account.none

def signalOrdered (program : Program) (thrower : Element) : Tag → Tag → Prop
  | .resumed visit _, .continuation => Preempts program visit thrower
  | _, _ => False

/-- Two resumptions of one subscription numbered apart have a holder. -/
theorem holder_of_apart {program : Program} {visit : Visit} {n m : Nat} (distinct : n ≠ m)
    (first : n = 0 ∨ ∃ holder, Holder program visit holder) (second : m = 0 ∨ ∃ holder, Holder program visit holder) :
    ∃ holder, Holder program visit holder := by
  rcases first with rfl | held
  · rcases second with rfl | held
    · exact absurd rfl distinct
    · exact held
  · exact held

/-- **The Signal throw's pairing lemma**: its continuation against each resumption that does not remove it first,
two resumptions (closed by a block's join when one holds their anchors apart), and a resumption against a second
occurrence of its own subscription are `Concurrent .signalled` pairs. -/
noncomputable def signalFan (program : Program) (thrower : Element) (cross : Visit → Visit → Option ElementId)
    (member : thrower ∈ program.elements) (throws : Laws.Flow.SignalThrow thrower) (crossing : Crossing program cross) :
    FanOut program where
  mechanism := .signalled
  tags := signalTags program thrower
  arm := signalArms program thrower cross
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
      simp only [signalArms, signalPairArm]
      by_cases same : visit = other
      · subst same
        have apart : n ≠ m := fun h => distinct (by rw [h])
        obtain ⟨holder, held⟩ := holder_of_apart apart ts.2 tt.2
        simp only [↓reduceIte]
        exact .itself ts.1 held
      · simp only [same, Ne.symm same, ↓reduceIte]
        rw [crossing.comm other visit]
        cases joined : cross visit other with
        | some join => exact .ascendedClosed ts.1 tt.1 same (crossing.closed visit other join joined)
        | none => exact .ascended ts.1 tt.1 same (crossing.open_ visit other joined)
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
  | .resumed _ _, _ => (pathFrom fun visit => Catcher program thrower visit ∧ NonInterrupting visit).account program
  | _, _ => Account.none

/-- Two catchers of one raise: the raise resumes one catcher, so they never run together. -/
def escalationOrdered : Tag → Tag → Prop
  | .resumed _ _, .resumed _ _ => True
  | _, _ => False

/-- **The Escalation throw's pairing lemma**: its continuation against a catcher that does not interrupt it is a
`Concurrent .escalated` pair, the catchers together one account. -/
def escalationFan (program : Program) (thrower : Element) (member : thrower ∈ program.elements)
    (escalates : Escalates thrower) : FanOut program where
  mechanism := .escalated
  tags := escalationTags program thrower
  arm := escalationArms program thrower
  ordered := escalationOrdered
  pairs s t distinct ts tt os _ := by
    match s, t, ts, tt, os with
    | .continuation, .continuation, _, _, _ => exact absurd rfl distinct
    | .continuation, .resumed _ _, _, _, _ => exact .inl (.escalated member escalates)
    | .resumed _ _, .continuation, _, _, _ => exact .inr (.escalated member escalates)
    | .resumed _ _, .resumed _ _, _, _, os => exact absurd trivial os
    | .flow _, _, ts, _, _ | .child _, _, ts, _, _ | .index _, _, ts, _, _ => exact ts.elim
    | .continuation, .flow _, _, tt, _ | .continuation, .child _, _, tt, _ | .continuation, .index _, _, tt, _
    | .resumed _ _, .flow _, _, tt, _ | .resumed _ _, .child _, _, tt, _ | .resumed _ _, .index _, _, tt, _ =>
      exact tt.elim

/-! ## writes -/

open Classical in
/-- A Conditional resumption's path against another of one write or arming: against a second occurrence of itself
`itselfAt`, against one anchored in another region of a block stopping at its join (`pathTo`), else to its next wait. -/
noncomputable def conditionalArm (program : Program) (cross : Visit → Visit → Option ElementId) (visit other : Visit) :
    Account :=
  if visit = other then itselfAt program visit
  else match cross visit other with
    | some join => (pathTo join (· = visit)).account program
    | none => (pathFrom (· = visit)).account program

/-- The writer's names are not empty. -/
def Writes (program : Program) (writer : Element) : Prop :=
  (Written program writer).names ≠ [] ∨ (Written program writer).all = true

def writeTags (program : Program) (writer : Element) : Tag → Prop
  | .continuation => Writes program writer
  | .child id => Writes program writer ∧ ∃ header payload subscription, writer.scope? = some (header, payload) ∧
      payload.kind.start? = some subscription ∧ id = header.id
  | .resumed visit occurrence => WriteWakes program (Written program writer) visit ∧
      ¬ ClosedRelease program writer visit ∧ (occurrence = 0 ∨ ∃ holder, Holder program visit holder)
  | _ => False

open Classical in
noncomputable def writeArms (program : Program) (writer : Element) (cross : Visit → Visit → Option ElementId) :
    Tag → Tag → Account
  | .continuation, .resumed visit _ =>
    (resumptionOf program writer (decide (Preempts program visit writer))).account program
  | .continuation, _ => (resumptionOf program writer false).account program
  | .child id, _ => (enteredFrom program id branchWalk).account program
  | .resumed visit _, .resumed other _ => conditionalArm program cross visit other
  | .resumed visit _, _ => (pathFrom (· = visit)).account program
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
    {visit other : Visit} {n m : Nat} (distinct : Tag.resumed visit n ≠ Tag.resumed other m)
    {written written' : NameSet} (catching : WriteWakes program written visit)
    (catching' : WriteWakes program written' other)
    (first : n = 0 ∨ ∃ holder, Holder program visit holder) (second : m = 0 ∨ ∃ holder, Holder program other holder)
    (together : ¬ (visit ≠ other ∧ (¬ Together program visit other ∨ PendingApart program visit other))) :
    Concurrent program .writes (conditionalArm program cross visit other) (conditionalArm program cross other visit) := by
  obtain ⟨holder, held, catches⟩ := catching.owned
  have catching' : Wakeable program other := ⟨written', catching'⟩
  simp only [conditionalArm]
  by_cases same : visit = other
  · subst same
    have apart : n ≠ m := fun h => distinct (by rw [h])
    obtain ⟨id, holds⟩ := holder_of_apart apart first second
    simp only [↓reduceIte]
    exact .writes held (.itself catches holds)
  · simp only [same, Ne.symm same, ↓reduceIte]
    rw [crossing.comm other visit]
    have both : Together program visit other := Classical.byContradiction fun no => together ⟨same, .inl no⟩
    have kept : ¬ PendingApart program visit other := fun held => together ⟨same, .inr held⟩
    cases joined : cross visit other with
    | some join => exact .writes held (.rivalsClosed catches catching' both kept (crossing.closed visit other join joined))
    | none => exact .writes held (.rivals catches catching' both kept (crossing.open_ visit other joined))

theorem continuation_writes {program : Program} {writer : Element} {visit : Visit} (member : writer ∈ program.elements)
    (wrote : Writes program writer) (wakes : WriteWakes program (Written program writer) visit)
    (open_ : ¬ ClosedRelease program writer visit) {cross : Visit → Visit → Option ElementId} {n : Nat} :
    Concurrent program .writes (writeArms program writer cross .continuation (.resumed visit n))
      (writeArms program writer cross (.resumed visit n) .continuation) := by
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
    (member : writer ∈ program.elements) (crossing : Crossing program cross) : FanOut program where
  mechanism := .writes
  tags := writeTags program writer
  arm := writeArms program writer cross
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

def firedTags (program : Program) (writer : Element) (boundary : Boundary) : Tag → Prop
  | .continuation => catchWrites boundary.subscription ≠ []
  | .resumed visit occurrence => WriteWakes program { names := catchWrites boundary.subscription } visit ∧
      ¬ ClosedRelease program writer visit ∧ (occurrence = 0 ∨ ∃ holder, Holder program visit holder)
  | _ => False

noncomputable def firedArms (program : Program) (boundary : Boundary) (cross : Visit → Visit → Option ElementId) :
    Tag → Tag → Account
  | .continuation, _ => (boundaryPath program boundary).account program
  | .resumed visit _, .resumed other _ => conditionalArm program cross visit other
  | .resumed visit _, _ => (pathFrom (· = visit)).account program
  | _, _ => Account.none

def firedOrdered (program : Program) : Tag → Tag → Prop
  | .resumed visit _, .resumed other _ =>
    visit ≠ other ∧ (¬ Together program visit other ∨ PendingApart program visit other)
  | _, _ => False

/-- **A writing boundary's pairing lemma**: the path its firing starts against each resumption its catch's writes may
make true, and two such resumptions, are `Concurrent .writes` pairs. -/
noncomputable def firedFan (program : Program) (writer : Element) (envelope : Envelope) (boundary : Boundary)
    (cross : Visit → Visit → Option ElementId) (member : writer ∈ program.elements)
    (enveloped : writer.envelope? = some envelope) (attached : boundary ∈ envelope.boundaries)
    (crossing : Crossing program cross) : FanOut program where
  mechanism := .writes
  tags := firedTags program writer boundary
  arm := firedArms program boundary cross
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

noncomputable def armArms (program : Program) (element : Element) (cross : Visit → Visit → Option ElementId) :
    Tag → Tag → Account
  | .continuation, .resumed visit _ => armedBeside program element visit
  | .resumed visit _, .resumed other _ => conditionalArm program cross visit other
  | .resumed visit _, _ => (pathFrom (· = visit)).account program
  | _, _ => Account.none

/-- A firing that clears the entry's begun work, and two firings of one contest, which the input ranks. -/
def armOrdered (program : Program) (element : Element) : Tag → Tag → Prop
  | .resumed visit _, .continuation => Clears program element visit
  | .resumed visit _, .resumed other _ => Contested program visit other
  | _, _ => False

/-- **The arming's pairing lemma**: each firing against what it stands beside unless it clears it, and two
firings in distinct contests (closed by a block's join when one holds their anchors apart), are `Concurrent .armed`
pairs. -/
noncomputable def armFan (program : Program) (element : Element) (cross : Visit → Visit → Option ElementId)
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
      simp only [armArms, conditionalArm]
      simp only [same, Ne.symm same, ↓reduceIte]
      rw [crossing.comm other visit]
      cases joined : cross visit other with
      | some join => exact .rivalsClosed armed armed' same os (crossing.closed visit other join joined)
      | none => exact .rivals armed armed' same os (crossing.open_ visit other joined)
    | .flow _, _, ts, _, _, _ | .child _, _, ts, _, _, _ | .index _, _, ts, _, _, _ => exact ts.elim
    | .continuation, .flow _, _, tt, _, _ | .continuation, .child _, _, tt, _, _ | .continuation, .index _, _, tt, _, _
    | .resumed _ _, .flow _, _, tt, _, _ | .resumed _ _, .child _, _, tt, _, _ | .resumed _ _, .index _, _, tt, _, _ =>
      exact tt.elim

/-! ## rejoined -/

/-- A continuation one quiescent round offers, numbered by its parked occurrence: an Inclusive join's, one past the
first needing a holder telling the occurrences apart (`JoinHolder`), or that of the Parallel join `beside` offered with
them. One Parallel join per fan-out instance: two Parallel joins are no `rejoined` pair, since each fires in the closure
of its last arrival, whose fan-out pairs them. -/
def rejoinTags (program : Program) (beside : Option ElementId) : Tag → Prop
  | .resumed (.completes join) occurrence => join ∈ program.elements ∧
      ((InclusiveJoin join ∧ (occurrence = 0 ∨ ∃ holder, JoinHolder program join holder)) ∨
        (ParallelJoin join ∧ beside = some join.header.id ∧ occurrence = 0))
  | _ => False

open Classical in
noncomputable def rejoinArms (program : Program) : Tag → Tag → Account
  | .resumed (.completes join) _, .resumed (.completes other) _ =>
    if join = other then itselfHeld program branchWalk (.completes join) (JoinHolder program join)
    else (continuationOf program join).account program
  | _, _ => Account.none

/-- Two distinct joins sharing one identifier, which admission's unique identifiers exclude. -/
def rejoinOrdered : Tag → Tag → Prop
  | .resumed (.completes join) _, .resumed (.completes other) _ => join ≠ other ∧ join.header.id = other.header.id
  | _, _ => False

/-- **The re-offer's pairing lemma**: the continuations of two Inclusive joins one quiescent round offers, of an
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
