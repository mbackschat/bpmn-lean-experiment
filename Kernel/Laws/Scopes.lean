module

public import Kernel.Hooks
import Kernel.Laws.Hooks
public import Kernel.Laws.State.Derived
public import Kernel.Laws.Flow.Sources
public import Kernel.Laws.Step.Elements
public import Kernel.Feature.Scopes
import all Kernel.Feature.Scopes
import Kernel.Laws.State.Attached

/-! # Laws of Scopes

The rules of the [scopes semantics](../../docs/kernel/semantics/SCOPES-SEMANTICS-SPEC.md#interpretation), independent
of `Kernel.Feature.Scopes`' and `Kernel.Step`'s code: a token reaching a Scope creates exactly one fresh scope
occurrence, owned by the arriving occurrence, holding exactly the inputs evaluated at that entry, so a re-entered Scope
reads no local of an earlier occurrence; each traversal's occurrence has an activation one greater than the previous;
a scope occurrence completes exactly when nothing remains in it, and its completion removes it and continues the parent
once, one token per outgoing flow; a command addressed to an occurrence that is no longer live is rejected; a Terminate
End clears its scope occurrence keeping only itself; and an interrupting Event Sub-Process start withdraws the boundaries
of the Sub-Process it interrupts and clears its parent keeping only the handler, while a non-interrupting one leaves the
parent's work running.

The laws take the evaluated inputs, the outgoing flows and the occurrences a clearing keeps as parameters, since
computing them is the IL's and `Kernel.Feature.Data`'s; clearing is `Kernel.Laws.State.ClearsInside`. Nothing
executable imports this module.

Each law is followed by its non-vacuity witness: values that satisfy it and, where the law could otherwise hold of
everything, values that violate it.
-/

@[expose] public section

namespace Kernel.Laws.Scopes

variable {le : Issue → Issue → Bool}

open Kernel
open Kernel.Laws.State (ClearsInside)

/-! ## Entry -/

/-- A token reaching a Scope (`isScope`) as the occurrence `arriving` creates exactly one fresh scope occurrence owned by
it, a child of the arriving occurrence's scope occurrence, whose own variables are exactly `inputs` (`SUBPROC`,
`NSC-ENTER-01`, `SRE-INIT-01`). -/
def Enters (isScope : Bool) (arriving : Occurrence) (inputs : List (String × Value)) (before after : State) : Prop :=
  isScope = true → ∃ fresh ∈ after.scopes, (∀ old ∈ before.scopes, old.id ≠ fresh.id) ∧
    fresh.occurrence = some arriving.id ∧ fresh.parent = some arriving.scope ∧
    (∀ other ∈ after.scopes, other.occurrence = some arriving.id → other.id = fresh.id) ∧
    ∀ entries, after.variables[fresh.id]? = some entries → entries = Variables.ofBindings inputs

/-- An element's next activation in an instance (`SRE-FRESH-01`): one greater than the count of its earlier
occurrences there, the first being 1, so no identity is reused. -/
def NextActivation (processInstance : InstanceName) (element : ElementId) (counts : List ActivationCount) (activation : Nat) : Prop :=
  (∀ counter ∈ counts, counter.processInstance = processInstance → counter.element = element → counter.role = .element →
    activation = counter.count + 1) ∧
  ((∀ counter ∈ counts, ¬ (counter.processInstance = processInstance ∧ counter.element = element ∧ counter.role = .element)) →
    activation = 1)

/-! ## Completion -/

/-- Nothing remains in `scope`: no token, no open item that keeps it alive, no begun occurrence, no child scope
occurrence and no parked join or held wait (`SUBPROC-QUIESCE-01`); a passive item, a dormant Event Sub-Process start,
keeps nothing alive. -/
def Idle (s : State) (scope : ScopeOccurrenceId) : Prop :=
  (∀ token ∈ Laws.State.allQueuedTokens s, token.busyScope ≠ scope) ∧
  (∀ item ∈ itemList s.openItems, item.passive = false → item.scope ≠ scope) ∧
  (∀ occurrence ∈ s.occurrences, occurrence.begun = true → occurrence.scope ≠ scope) ∧
  (∀ child ∈ s.scopes, child.parent ≠ some scope) ∧
  (∀ join ∈ s.slots.parked, join.occurrence.scope ≠ scope) ∧ ∀ wait ∈ s.slots.held, wait.scope ≠ scope

/-- A scope occurrence completes exactly when it is idle, whatever the declaration order and the other live occurrences
of its element. -/
def CompletesWhenIdle (s : State) (scope : ScopeOccurrenceId) (completes : Bool) : Prop :=
  completes = true ↔ Idle s scope

/-- An idle scope occurrence's completion removes it and continues its parent once: one token on each outgoing flow
in `parent`, every other token kept (`SCPH-EXIT-01`, `NSC-QUIESCE-01`). -/
def ContinuesOnce (scope parent : ScopeOccurrenceId) (outgoing : List FlowId) (before after : State) : Prop :=
  Idle before scope →
    (∀ left ∈ after.scopes, left.id ≠ scope) ∧
    ∃ kept source, Laws.State.allQueuedTokens after = kept ++ outgoing.map (Token.flow · parent source) ∧
      ∀ token ∈ kept, token ∈ Laws.State.allQueuedTokens before

/-- A command addressed to an occurrence that is no longer live (`live = false`), a completed Scope's or an earlier
iteration's, is rejected (`SUBPROC-REFUSE-01`, `SRE-STALE-01`). -/
def StaleRejected (live : Bool) (result : Except Failure State) : Prop :=
  live = false → ∃ code, result = .error (.rejected code)

/-! ## Terminate and Event Sub-Processes -/

/-- A Terminate End (`terminates`) arriving in `scope` as occurrence `own` clears the scope occurrence, keeping it and
only its own occurrence (`TEND-REGION-01`, §13.5.6). -/
def TerminateClears (terminates : Bool) (scope : ScopeOccurrenceId) (own : OccurrenceId) (before after : State) : Prop :=
  terminates = true → ClearsInside before after scope [own]

/-- The occurrence `host` an interrupting start in `parent` interrupts as an Activity: the one owning `parent`, unless
`parent` is a called instance's root, which its Call in the caller owns and whose boundaries stay armed (CIB-INT-0044's
boundary, CIB's reading; §13.3.4 would read the Call as interrupted). -/
def InterruptedHost (s : State) (parent : ScopeOccurrenceId) (host : OccurrenceId) : Prop :=
  ∃ entry ∈ s.scopes, entry.id = parent ∧ entry.calledInstance = none ∧ entry.occurrence = some host

/-- An interrupting start in `parent` withdraws the boundaries of the Activity it interrupts, interrupting or not: no
new Event Handler of it may start (§13.5.4), and a boundary Event is one (§10.5.6; CIB-INT-0044). No item attached to
the interrupted host stays open; every other open item, every begun occurrence and the scope tree stay, and nothing is
added. -/
structure WithdrawsHost (before withdrawn : State) (parent : ScopeOccurrenceId) : Prop where
  disarmed : ∀ host, InterruptedHost before parent host → ∀ item ∈ itemList withdrawn.openItems, item.attachedTo ≠ some host
  itemsKept : ∀ item ∈ itemList before.openItems, (∀ host, InterruptedHost before parent host → item.attachedTo ≠ some host) →
    item ∈ itemList withdrawn.openItems
  noNewItems : ∀ item ∈ itemList withdrawn.openItems, item ∈ itemList before.openItems
  begunKept : ∀ occurrence ∈ before.occurrences, occurrence.begun = true → occurrence ∈ withdrawn.occurrences
  scopesKept : withdrawn.scopes = before.scopes

/-- An interrupting Event Sub-Process start (`interrupting`) withdraws the boundaries of the Sub-Process it interrupts
(`WithdrawsHost`), then clears its parent scope occurrence, keeping only the handler's occurrence and its start's
reservation (`kept`) (§13.5.4, IMESP). -/
def InterruptingStart (interrupting : Bool) (parent : ScopeOccurrenceId) (kept : List OccurrenceId) (before after : State) :
    Prop :=
  interrupting = true → ∃ withdrawn, WithdrawsHost before withdrawn parent ∧ ClearsInside withdrawn after parent kept

/-- A non-interrupting one leaves every occurrence and open item of its parent running. -/
def NonInterruptingStart (interrupting : Bool) (before after : State) : Prop :=
  interrupting = false →
    (∀ occurrence ∈ before.occurrences, occurrence ∈ after.occurrences) ∧ ∀ item ∈ itemList before.openItems, item ∈ itemList after.openItems

/-! ## The state invariant under Scopes' hooks

Scopes' share of the proof wave's state-invariant lane (P2), stated over `ScopesOps`, generic in `inv`;
`Kernel.Proofs.Step` fills `ScopesOps` for `Laws.State.WellFormed`. An idle Scope completes its owning occurrence,
which is begun. -/

/-- What Scopes' hooks need of the state operations they apply, for an invariant `inv`. -/
structure ScopesOps (program : Program) (inv : State → Prop) : Prop where
  /-- Holding an occurrence that stands, whose InputSet is unavailable. -/
  hold : ∀ state held, inv state → held ∈ state.occurrences → held.begun = true → inv (state.hold held)
  /-- Queuing the cancellation of an occurrence: a held Event Sub-Process's start reservation (`heldStart`). -/
  cancel : ∀ state id, inv state → inv (state.signal (.cancel id))
  /-- The occurrence that owns a standing scope occurrence is begun. -/
  owner : ∀ state scope occurrence, inv state → scope ∈ state.scopes → occurrence ∈ state.occurrences →
    scope.occurrence = some occurrence.id → occurrence.begun = true
  /-- The completion of a begun occurrence that stands. -/
  complete : ∀ state occurrence leave writes rule, inv state → occurrence ∈ state.occurrences →
    occurrence.begun = true → (∀ selected, leave = .flows selected → selected = []) →
    inv (state.signal (.complete occurrence.id leave writes rule))
  /-- Disarming the Sub-Process occurrence whose boundaries an interrupting Event Sub-Process withdraws. -/
  disarm : ∀ state host, inv state → inv (state.disarm host)
  /-- An interrupting Event Sub-Process's clearing of the scope occurrence its begun occurrence runs in, keeping that
  occurrence and its start Event's reservation, which lies there; the occurrence stands and the reservation stays
  claimable there. -/
  clear : ∀ le state occurrence (inner : Option OccurrenceId), inv state → occurrence ∈ state.occurrences →
    occurrence.begun = true →
    (∀ id ∈ inner.toList, Laws.State.Beginnable state occurrence.scope id ∧ Laws.State.Unclaimed state id ∧
      ∀ found ∈ state.occurrences, found.id = id → found.scope = occurrence.scope) →
    inv (state.clearInside le occurrence.scope (occurrence.id :: inner.toList)) ∧
      occurrence ∈ (state.clearInside le occurrence.scope (occurrence.id :: inner.toList)).occurrences ∧
      ∀ id ∈ inner.toList,
        Laws.State.Beginnable (state.clearInside le occurrence.scope (occurrence.id :: inner.toList)) occurrence.scope id ∧
        Laws.State.Unclaimed (state.clearInside le occurrence.scope (occurrence.id :: inner.toList)) id
  /-- An interrupting Event Sub-Process's firing clearing the scope occurrence it fires in, where it stands its
  `asyncBefore` as a job (R-06, `Ctx.interruptInside`): nothing kept, and the scope occurrence stands. -/
  clearFired : ∀ le state scope, inv state → scope ∈ Laws.State.scopeIds state →
    inv (state.clearInside le scope) ∧ scope ∈ Laws.State.scopeIds (state.clearInside le scope)
  /-- The journal facts of the locals a Scope is entered with. -/
  recordWrites : ∀ state facts, inv state → inv (state.recordWrites facts)
  /-- A Scope's occurrence entered below the scope occurrence its begun occurrence runs in, which owns it and runs its
  element: the occurrences stay, the entered scope occurrence stands, and a reservation claimable in the parent is
  claimable in it. -/
  enter : ∀ state element locals occurrence (inner : Option OccurrenceId), inv state → occurrence ∈ state.occurrences →
    occurrence.begun = true → element = occurrence.element → Laws.Flow.OwnsNone state occurrence.id →
    (∀ id ∈ inner.toList, Laws.State.Beginnable state occurrence.scope id ∧ Laws.State.Unclaimed state id) →
    inv (state.enterScope element occurrence.scope locals (some occurrence.id)).1 ∧
      (state.enterScope element occurrence.scope locals (some occurrence.id)).1.occurrences = state.occurrences ∧
      (state.enterScope element occurrence.scope locals (some occurrence.id)).2 ∈
        Laws.State.scopeIds (state.enterScope element occurrence.scope locals (some occurrence.id)).1 ∧
      ∀ id ∈ inner.toList,
        Laws.State.Beginnable (state.enterScope element occurrence.scope locals (some occurrence.id)).1
          (state.enterScope element occurrence.scope locals (some occurrence.id)).2 id ∧
        Laws.State.Unclaimed (state.enterScope element occurrence.scope locals (some occurrence.id)).1 id
  /-- A begin that continues by its flows, in a scope occurrence that stands and some occurrence owns if it names a
  reservation, naming distinct reservations beginnable there that nothing claims, and no Event Sub-Process start's,
  from where `Laws.Flow.BeginAnchored` says. -/
  begin : ∀ state request, inv state → request.scope ∈ Laws.State.scopeIds state → request.inner = none →
    request.continuation = .flow →
    (∀ id, request.reserved = some id → ∃ entry ∈ state.scopes, entry.id = request.scope ∧ entry.occurrence.isSome) →
    (Laws.State.names request).Nodup →
    (∀ id ∈ Laws.State.names request, Laws.State.Beginnable state request.scope id ∧ Laws.State.Unclaimed state id) →
    Laws.Flow.BeginAnchored inv program state request → inv (state.signal (.begin request))
  /-- The instance end an interrupting Event Sub-Process of the root queues once it completes, with a failure exactly when
  the instance fails. -/
  endInstance : ∀ state status failure, inv state → (failure.isSome = true ↔ status = .failed) →
    inv (state.signal (.endInstance status failure))
  /-- The Error that began the handler the root ends with (`State.handling`). -/
  handling : ∀ state handledError, inv state → inv { state with handledError }
  /-- The scope occurrence an interrupting Event Sub-Process cleared (`State.interrupt`). -/
  interrupt : ∀ state interrupted, inv state → inv { state with interrupted }
  /-- A queued signal keeps the scope occurrences. -/
  signalScopes : ∀ (state : State) signal, (state.signal signal).scopes = state.scopes

/-- `Hooks.completeScope` keeps `inv`: an idle Scope completes its owner, and one whose end ends the instance then ends it. -/
theorem completeScope_keeps {inv : State → Prop} {ctx : Ctx} (ops : ScopesOps ctx.program inv) {header : Header}
    {payload : ScopePayload} {scope : ScopeOccurrence} {owner : Occurrence} {state after : State} (holds : inv state)
    (member : scope ∈ state.scopes) (owned : owner ∈ state.occurrences) (link : scope.occurrence = some owner.id)
    (ran : Feature.Scopes.completeScope ctx header payload scope owner state = .ok after) : inv after := by
  unfold Feature.Scopes.completeScope at ran
  have left := ops.complete _ _ (Feature.Scopes.leaveOf owner (state.interrupted.contains scope.id)) (.scope scope.id)
    .outward holds owned (ops.owner _ _ _ holds member owned link) fun _ same => by
      unfold Feature.Scopes.leaveOf at same; split at same <;> cases same
  split at ran
  · cases ran
    split
    · exact ops.endInstance _ _ _ left (by simp)
    · exact ops.endInstance _ _ _ left (by simp [Laws.State.terminated_ne_failed])
  · cases ran; exact left

/-- A begin of a child of the element a scope occurrence calling no instance and no frame was entered for, in it, naming only a
reservation that lies where that scope occurrence was entered, and no incoming flow, comes from that entry. -/
theorem entered_anchored {inv : State → Prop} {program : Program} {state : State} {request : BeginRequest}
    {entry : ScopeOccurrence} {anchor : ElementId} (member : entry ∈ state.scopes) (named : entry.id = request.scope)
    (element : entry.element = some anchor) (uncalled : entry.calledInstance = none ∧ entry.frame = false)
    (child : ∃ child ∈ program.children (some anchor), child.header.id = request.element)
    (reserved : ∀ occurrence ∈ state.occurrences, request.reserved = some occurrence.id →
      entry.parent = some occurrence.scope)
    (incoming : request.incoming = none) : Laws.Flow.BeginAnchored inv program state request :=
  ⟨⟨anchor, .inr (.inl child), .inl (.inr (.inl ⟨entry, member, element, .inr ⟨named, uncalled⟩⟩))⟩,
    fun occurrence inside same => .inr ⟨entry, member, named, reserved occurrence inside same, uncalled.1⟩,
    fun _ some_ => by rw [incoming] at some_; cases some_⟩

/-- Bare begins of a Scope's implicit start, children of the element a scope occurrence that stands, calls no instance
and is no frame was entered for, queued in it, keep `inv`. -/
theorem implicitBegins_keeps {inv : State → Prop} {program : Program} (ops : ScopesOps program inv)
    {scope : ScopeOccurrenceId} {anchor : ElementId} :
    ∀ (elements : List ElementId) (state : State), inv state →
      (∃ entry ∈ state.scopes, entry.id = scope ∧ entry.element = some anchor ∧ entry.calledInstance = none ∧ entry.frame = false) →
      (∀ element ∈ elements, ∃ child ∈ program.children (some anchor), child.header.id = element) →
      inv (elements.foldl (fun state element => state.signal (.begin { element, scope })) state)
  | [], _, holds, _, _ => holds
  | element :: rest, state, holds, ⟨entry, member, named, rest_⟩, children => by
    have stands : scope ∈ Laws.State.scopeIds state := List.mem_map.mpr ⟨entry, member, named⟩
    refine implicitBegins_keeps ops rest _ (ops.begin _ _ holds stands rfl rfl (fun _ none => by cases none)
      (by simp [Laws.State.names]) (by simp [Laws.State.names])
      (entered_anchored member named rest_.1 rest_.2 (children element (List.mem_cons_self ..))
        (fun _ _ none => by cases none) rfl)) ?_ fun other later => children other (List.mem_cons_of_mem _ later)
    rw [ops.signalScopes]
    exact ⟨entry, member, named, rest_⟩

/-- A scope occurrence entered for an occurrence belongs to it, runs the element it was entered for, lies in the scope
occurrence it was entered in, calls no instance and is no frame. -/
theorem enterScope_owned (state : State) (element : ElementId) (parent : ScopeOccurrenceId)
    (locals : List (String × Value)) (id : OccurrenceId) :
    ∃ entry ∈ (state.enterScope element parent locals (some id)).1.scopes,
      entry.id = (state.enterScope element parent locals (some id)).2 ∧ entry.occurrence = some id ∧
        entry.element = some element ∧ entry.parent = some parent ∧ entry.calledInstance = none ∧ entry.frame = false := by
  rw [Laws.State.enterScope_eq]
  exact ⟨_, Laws.State.mem_scopeList.mpr ⟨_, Std.ExtTreeMap.getElem?_insert_self⟩, rfl, rfl, rfl,
    Laws.State.ScopeOccurrenceId.parent?_child _ _ _, rfl, rfl⟩

/-- The start Event `Feature.Scopes.innerStart?` chooses is a child of the Scope. -/
theorem innerStart?_child {ctx : Ctx} {scope start : ElementId} {payload : ScopePayload}
    (chosen : Feature.Scopes.innerStart? ctx scope payload = some start) :
    ∃ child ∈ ctx.program.children (some scope), child.header.id = start := by
  unfold Feature.Scopes.innerStart? at chosen
  obtain ⟨⟨header, typed⟩, found, rfl⟩ := Option.map_eq_some_iff.mp chosen
  have member : (header, typed) ∈ (ctx.program.children (some scope)).filterMap Element.start? := by
    split at found <;> exact List.mem_of_find?_eq_some found
  obtain ⟨child, inside, started⟩ := List.mem_filterMap.mp member
  exact ⟨child, inside, congrArg Header.id (Laws.Step.start?_header started)⟩

/-- A monadic fold that keeps its accumulator or appends the element's identifier collects only identifiers of the
elements it folds over, beyond its start. -/
theorem foldlM_ids (step : List ElementId → Element → Except Failure (List ElementId))
    (appends : ∀ begun child after, step begun child = .ok after →
      ∀ name ∈ after, name ∈ begun ∨ name = child.header.id) :
    ∀ (children : List Element) begun result, children.foldlM step begun = .ok result →
      ∀ name ∈ result, name ∈ begun ∨ ∃ child ∈ children, child.header.id = name
  | [], begun, result, ran, name, member => by
    simp only [List.foldlM, pure, Except.pure, Except.ok.injEq] at ran
    exact .inl (ran ▸ member)
  | child :: rest, begun, result, ran, name, member => by
    simp only [List.foldlM, bind, Except.bind] at ran
    split at ran
    · cases ran
    · rename_i after stepped
      rcases foldlM_ids step appends rest after result ran name member with old | ⟨found, inside, same⟩
      · exact (appends begun child after stepped name old).imp id fun same => ⟨child, List.mem_cons_self .., same.symm⟩
      · exact .inr ⟨found, List.mem_cons_of_mem _ inside, same⟩

/-- The children `Feature.Scopes.implicitStart` begins are children of the Scope. -/
theorem implicitStart_children {ctx : Ctx} {scope : ElementId} {begun : List ElementId}
    (ran : Feature.Scopes.implicitStart ctx scope = .ok begun) :
    ∀ element ∈ begun, ∃ child ∈ ctx.program.children (some scope), child.header.id = element := by
  intro element member
  unfold Feature.Scopes.implicitStart at ran
  refine (foldlM_ids _ (fun begun child after stepped id inside => ?_) _ [] begun ran element member).resolve_left
    (by simp)
  split at stepped
  · cases stepped
    exact .inl inside
  · split at stepped
    · cases stepped
      simpa using inside
    · cases stepped

/-- Disarming keeps an Event Sub-Process start's reservation claimable where it lies. -/
theorem disarm_ready {state : State} {scope : ScopeOccurrenceId} {inner : Option OccurrenceId} (host : OccurrenceId)
    (ready : ∀ id ∈ inner.toList, Laws.State.Beginnable state scope id ∧ Laws.State.Unclaimed state id ∧
      ∀ found ∈ state.occurrences, found.id = id → found.scope = scope) :
    ∀ id ∈ inner.toList, Laws.State.Beginnable (state.disarm host) scope id ∧ Laws.State.Unclaimed (state.disarm host) id ∧
      ∀ found ∈ (state.disarm host).occurrences, found.id = id → found.scope = scope := by
  intro id inner_
  obtain ⟨⟨⟨issued, facts⟩, unstaged⟩, unclaimed, lies⟩ := ready id inner_
  have sub := Laws.State.disarm_occurrences state host
  refine ⟨⟨⟨?_, fun o member same => ?_⟩, fun o member same => unstaged o (sub.subset member) same⟩, ?_,
    fun found member same => lies found (sub.subset member) same⟩
  · rw [Laws.State.disarm_def]; exact issued
  · obtain ⟨unbegun, free, inst, unjob⟩ := facts o (sub.subset member) same
    refine ⟨unbegun, fun item inside => free item (Laws.State.disarm_items state host inside), fun present => ?_, unjob⟩
    have same : (state.disarm host).scopeMap = state.scopeMap := by rw [Laws.State.disarm_def]
    have named : (state.disarm host).instanceId = state.instanceId := by rw [Laws.State.disarm_def]
    rw [Laws.State.instanceOf_congr same named, Laws.State.instanceOf_congr same named]
    exact inst (by simpa only [Laws.State.scopeIds, Laws.State.scopes_congr same] using present)
  · rw [Laws.State.disarm_def]; exact unclaimed

/-- `State.withdrawHost` keeps `inv`, a begun occurrence and a start reservation's claimability. -/
theorem withdrawHost_keeps {inv : State → Prop} {program : Program} (ops : ScopesOps program inv) {state : State}
    {scope : ScopeOccurrenceId} {occurrence : Occurrence} {inner : Option OccurrenceId} (holds : inv state)
    (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true)
    (ready : ∀ id ∈ inner.toList, Laws.State.Beginnable state occurrence.scope id ∧ Laws.State.Unclaimed state id ∧
      ∀ found ∈ state.occurrences, found.id = id → found.scope = occurrence.scope) :
    inv (state.withdrawHost scope) ∧ occurrence ∈ (state.withdrawHost scope).occurrences ∧
      (∀ id ∈ inner.toList, Laws.State.Beginnable (state.withdrawHost scope) occurrence.scope id ∧
        Laws.State.Unclaimed (state.withdrawHost scope) id ∧
        ∀ found ∈ (state.withdrawHost scope).occurrences, found.id = id → found.scope = occurrence.scope) ∧
      (state.withdrawHost scope).occurrences.Sublist state.occurrences := by
  rcases Laws.State.withdrawHost_cases state scope with same | ⟨host, same⟩ <;> rw [same]
  · exact ⟨holds, member, ready, .refl _⟩
  · exact ⟨ops.disarm _ _ holds, Laws.State.disarm_keeps_begun state host member begun, disarm_ready host ready,
      Laws.State.disarm_occurrences state host⟩

/-- What the entry of a Scope's occurrence leaves when it proceeds: the occurrence stands, and the scope occurrence it
entered stands, owned by it, of its element, directly below its scope occurrence, no called root and no frame, with its start
Event's reservation beginnable there, unclaimed and lying where the occurrence began. -/
def Entered (state : State) (occurrence : Occurrence) (inner : Option OccurrenceId) (scope : ScopeOccurrenceId) : Prop :=
  occurrence ∈ state.occurrences ∧
    (∃ entry ∈ state.scopes, entry.id = scope ∧ entry.occurrence = some occurrence.id ∧
      entry.element = some occurrence.element ∧ entry.parent = some occurrence.scope ∧ entry.calledInstance = none ∧ entry.frame = false) ∧
    ∀ id ∈ inner.toList, Laws.State.Beginnable state scope id ∧ Laws.State.Unclaimed state id ∧
      ∀ found ∈ state.occurrences, found.id = id → found.scope = occurrence.scope

/-- Entering a Scope keeps `inv`; one that proceeds leaves it `Entered`. -/
theorem enter_keeps {inv : State → Prop} {ctx : Ctx} (ops : ScopesOps ctx.program inv) {header : Header}
    {payload : ScopePayload} {occurrence : Occurrence} {inner : Option OccurrenceId} {state after : State}
    {result : Option ScopeOccurrenceId} (holds : inv state)
    (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true) (named : header.id = occurrence.element)
    (unowned : Laws.Flow.OwnsNone state occurrence.id)
    (claimable : ∀ id ∈ inner.toList, Laws.State.Beginnable state occurrence.scope id ∧
      Laws.State.Unclaimed state id)
    (lies : ∀ found ∈ state.occurrences, found.id ∈ inner.toList → found.scope = occurrence.scope)
    {unavailable : Except Failure (State × Option ScopeOccurrenceId)}
    (unavailableKeeps : ∀ after result, unavailable = .ok (after, result) → inv after ∧ result = none)
    (ran : Feature.Scopes.enter ctx header payload occurrence unavailable state = .ok (after, result)) :
    inv after ∧ ∀ scope, result = some scope → Entered after occurrence inner scope := by
  unfold Feature.Scopes.enter at ran
  simp only [bind, Except.bind] at ran
  split at ran
  · cases ran
  split at ran
  rotate_right
  · obtain ⟨kept, none_⟩ := unavailableKeeps _ _ ran
    exact ⟨kept, fun _ some_ => by rw [none_] at some_; cases some_⟩
  rename_i locals _
  obtain ⟨facts, shown⟩ : ∃ facts, state.recordOwned occurrence locals = state.recordWrites facts := ⟨_, rfl⟩
  have same := Laws.State.recordWrites_eq state facts
  have kept := ops.enter (state.recordWrites facts) header.id locals occurrence inner (ops.recordWrites _ _ holds)
    (by rw [same]; exact member) begun named (by rw [same]; exact unowned) (by
      rw [same]
      exact fun id inside => ⟨(claimable id inside).1.congr (fun _ held => held) rfl rfl rfl (Laws.State.instanceOf_congr rfl rfl),
        (claimable id inside).2⟩)
  have owned := enterScope_owned (state.recordWrites facts) header.id occurrence.scope locals occurrence.id
  rw [shown] at ran
  obtain ⟨entered, occurrences, _, ready⟩ := kept
  replace occurrences := occurrences.trans (by rw [same] : _ = state.occurrences)
  clear shown same
  generalize (state.recordWrites facts).enterScope header.id occurrence.scope locals (some occurrence.id) = pair
    at entered occurrences ready owned ran
  obtain ⟨entered_, scope⟩ := pair
  dsimp only at entered occurrences ready owned ran
  cases ran
  refine ⟨entered, fun _ same => ?_⟩
  cases same
  obtain ⟨opened, inside, same, ⟨isOwned, element_, parent, uncalled⟩⟩ := owned
  refine ⟨occurrences ▸ member, ⟨opened, inside, same, isOwned, named ▸ element_, parent, uncalled⟩,
    fun id reserved => ?_⟩
  exact ⟨(ready id reserved).1, (ready id reserved).2, fun found present held =>
      lies found (occurrences ▸ present) (held ▸ reserved)⟩

/-- Recording the Error a handler handles, where its end ends the instance, keeps `inv`, the occurrences and what a
reservation is claimable by. -/
theorem handling_keeps {inv : State → Prop} {program : Program} (ops : ScopesOps program inv) {state : State}
    (holds : inv state) (ends : Bool) (failure : Option InstanceFailure) :
    inv (if ends then state.handling failure else state) ∧
      (if ends then state.handling failure else state).occurrences = state.occurrences ∧
      ∀ scope id, Laws.State.Beginnable state scope id ∧ Laws.State.Unclaimed state id →
        Laws.State.Beginnable (if ends then state.handling failure else state) scope id ∧
          Laws.State.Unclaimed (if ends then state.handling failure else state) id := by
  cases ends
  · exact ⟨holds, rfl, fun _ _ ready => ready⟩
  · rw [ite_eq_left rfl, Laws.State.handling_eq]
    exact ⟨ops.handling _ _ holds, rfl, fun _ _ ready =>
      ⟨ready.1.congr (fun _ issued => issued) rfl rfl rfl fun _ => by apply Laws.State.instanceOf_congr <;> rfl, ready.2⟩⟩

/-- Marking the scope occurrence a handler cleared keeps `inv`, the occurrences and what a reservation is claimable by. -/
theorem interrupt_keeps {inv : State → Prop} {program : Program} (ops : ScopesOps program inv) {state : State}
    (holds : inv state) (marks : Bool) (cleared : ScopeOccurrenceId) :
    inv (if marks then state.interrupt cleared else state) ∧
      (if marks then state.interrupt cleared else state).occurrences = state.occurrences ∧
      ∀ scope id, Laws.State.Beginnable state scope id ∧ Laws.State.Unclaimed state id →
        Laws.State.Beginnable (if marks then state.interrupt cleared else state) scope id ∧
          Laws.State.Unclaimed (if marks then state.interrupt cleared else state) id := by
  cases marks
  · exact ⟨holds, rfl, fun _ _ ready => ready⟩
  · rw [ite_eq_left rfl, Laws.State.interrupt_eq]
    exact ⟨ops.interrupt _ _ holds, rfl, fun _ _ ready =>
      ⟨ready.1.congr (fun _ issued => issued) rfl rfl rfl fun _ => by apply Laws.State.instanceOf_congr <;> rfl, ready.2⟩⟩

/-- An interrupting Event Sub-Process's clearing at its firing (R-06, `Ctx.interruptInside`) of a scope occurrence that
stands keeps `inv`, and the scope occurrence stands. -/
theorem interruptInside_keeps {inv : State → Prop} {ctx : Ctx} (ops : ScopesOps ctx.program inv) {state : State}
    {scope : ScopeOccurrenceId} {handled : Option InstanceFailure} (holds : inv state)
    (present : scope ∈ Laws.State.scopeIds state) :
    inv (ctx.interruptInside scope [] handled state) ∧
      scope ∈ Laws.State.scopeIds (ctx.interruptInside scope [] handled state) := by
  have hosted : inv (state.withdrawHost scope) ∧ scope ∈ Laws.State.scopeIds (state.withdrawHost scope) := by
    rcases Laws.State.withdrawHost_cases state scope with same | ⟨host, same⟩ <;> rw [same]
    · exact ⟨holds, present⟩
    · have kept : (state.disarm host).scopeMap = state.scopeMap := by rw [Laws.State.disarm_def]
      exact ⟨ops.disarm _ _ holds, by simpa only [Laws.State.scopeIds, Laws.State.scopes_congr kept] using present⟩
  obtain ⟨cleared, stays⟩ := ops.clearFired ctx.positionLe _ scope hosted.1 hosted.2
  obtain ⟨marked, -, -⟩ := interrupt_keeps ops cleared ctx.interruptedEnds scope
  obtain ⟨recorded, -, -⟩ := handling_keeps ops marked (ctx.interruptionEndsInstance scope) handled
  refine ⟨by rw [Laws.Hooks.interruptInside_eq]; exact recorded, ?_⟩
  rw [Laws.Hooks.interruptInside_eq]
  dsimp only
  split <;> split <;> simpa only [Laws.State.handling_eq, Laws.State.interrupt_eq, Laws.State.scopeIds] using stays

/-- `Hooks.enterSubProcess` keeps `inv`: an interrupting Event Sub-Process first withdraws the boundaries of the Sub-Process
it interrupts and clears its parent occurrence, keeping its own occurrence and its start Event's reservation, which lies
there; then the Scope is entered, and one that proceeds is left `Entered`. -/
theorem enterSubProcess_keeps {inv : State → Prop} {ctx : Ctx} (ops : ScopesOps ctx.program inv) {header : Header}
    {payload : ScopePayload} {occurrence : Occurrence} {entry : ScopeEntry} {state after : State}
    {result : Option ScopeOccurrenceId} (holds : inv state)
    (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true) (named : header.id = occurrence.element)
    (unowned : Laws.Flow.OwnsNone state occurrence.id)
    (ready : ∀ id ∈ entry.inner.toList, Laws.State.Beginnable state occurrence.scope id ∧
      Laws.State.Unclaimed state id ∧ ∀ found ∈ state.occurrences, found.id = id → found.scope = occurrence.scope)
    (ran : Feature.Scopes.enterSubProcess ctx header payload occurrence entry state = .ok (after, result)) :
    inv after ∧ ∀ scope, result = some scope → Entered after occurrence entry.inner scope := by
  have claimable : ∀ id ∈ entry.inner.toList, Laws.State.Beginnable state occurrence.scope id ∧
      Laws.State.Unclaimed state id := fun id inner => ⟨(ready id inner).1, (ready id inner).2.1⟩
  have lies : ∀ found ∈ state.occurrences, found.id ∈ entry.inner.toList → found.scope = occurrence.scope :=
    fun found inside reserved => (ready found.id reserved).2.2 found inside rfl
  have held : ∀ (after : State) (result : Option ScopeOccurrenceId),
      (Except.ok (state.hold occurrence, none) : Except Failure (State × Option ScopeOccurrenceId)) = .ok (after, result) →
      inv after ∧ result = none := fun _ _ same => by
    cases same; exact ⟨ops.hold _ _ holds member begun, rfl⟩
  have heldStart : ∀ {base : State}, inv base → occurrence ∈ base.occurrences → ∀ (after : State)
      (result : Option ScopeOccurrenceId),
      (Except.ok (Feature.Scopes.heldStart occurrence entry.inner base, none) :
        Except Failure (State × Option ScopeOccurrenceId)) = .ok (after, result) → inv after ∧ result = none :=
    fun kept stands _ _ same => by
      cases same
      refine ⟨?_, rfl⟩
      unfold Feature.Scopes.heldStart
      split
      · exact ops.cancel _ _ (ops.hold _ _ kept stands begun)
      · exact ops.hold _ _ kept stands begun
  unfold Feature.Scopes.enterSubProcess at ran
  split at ran
  · exact enter_keeps ops holds member begun named unowned claimable lies held ran
  · exact enter_keeps ops holds member begun named unowned claimable lies held ran
  · split at ran
    · cases ran
    · split at ran
      · cases ran
      · rename_i interrupting _
        dsimp only at ran
        cases clears : (interrupting && !ctx.program.standsParent header.id)
        · rw [clears] at ran
          exact enter_keeps ops holds member begun named unowned claimable lies (heldStart holds member) ran
        · rw [clears] at ran
          rw [Laws.Hooks.interruptInside_eq] at ran
          dsimp only at ran
          obtain ⟨wHolds, wMember, wReady, wSub⟩ := withdrawHost_keeps (scope := occurrence.scope) ops holds member begun ready
          obtain ⟨cleared, stays, clearedReady⟩ :=
            ops.clear ctx.positionLe _ occurrence entry.inner wHolds wMember begun wReady
          obtain ⟨marked, unmoved, marks⟩ := interrupt_keeps ops cleared ctx.interruptedEnds occurrence.scope
          obtain ⟨recorded, occurrences, claims⟩ := handling_keeps ops marked (ctx.interruptionEndsInstance occurrence.scope) entry.handled
          rw [unmoved] at occurrences
          -- The clearing and its marks add no scope occurrence.
          have fewer : ∀ found ∈ (state.withdrawHost occurrence.scope |>.clearInside ctx.positionLe occurrence.scope
              (occurrence.id :: entry.inner.toList)).scopes, found ∈ state.scopes := fun found inside => by
            replace inside := (Laws.State.clearInside_shrinks _ _ _).1.subset inside
            rcases Laws.State.withdrawHost_cases state occurrence.scope with same | ⟨host, same⟩ <;> rw [same] at inside
            · exact inside
            · rw [Laws.State.disarm_def] at inside; exact inside
          refine enter_keeps ops recorded (occurrences ▸ stays) begun named (unowned.of_scopes fun found inside => fewer found (by
              split at inside <;> split at inside <;> simpa only [Laws.State.handling_eq, Laws.State.interrupt_eq] using inside))
            (fun id inner => claims _ _ (marks _ _ (clearedReady id inner)))
            (fun found inside reserved => ?_) (heldStart recorded (occurrences ▸ stays)) ran
          rw [occurrences] at inside
          obtain ⟨_, shape⟩ := Laws.State.clearInside_eq (le := ctx.positionLe) (state.withdrawHost occurrence.scope)
            occurrence.scope (occurrence.id :: entry.inner.toList)
          rw [shape] at inside
          exact lies found (wSub.subset ((Laws.State.occurrenceList_filter_sublist _ _).subset inside)) reserved

/-- `Hooks.behaveSubProcess` keeps `inv`: the begin of the entered Scope's start Event in the scope occurrence it entered, an
Event Sub-Process's triggered start with the reservation its firing held, which lies where the Scope's occurrence began,
or its implicit start. -/
theorem behaveSubProcess_keeps {inv : State → Prop} {ctx : Ctx} (ops : ScopesOps ctx.program inv) {header : Header}
    {payload : ScopePayload} {occurrence : Occurrence} {entry : ScopeEntry} {scope : ScopeOccurrenceId}
    {state after : State} (holds : inv state) (named : header.id = occurrence.element)
    (entered : ∃ opened ∈ state.scopes, opened.id = scope ∧ opened.occurrence = some occurrence.id ∧
      opened.element = some occurrence.element ∧ opened.parent = some occurrence.scope ∧ opened.calledInstance = none ∧ opened.frame = false)
    (ready : ∀ id ∈ entry.inner.toList, Laws.State.Beginnable state scope id ∧ Laws.State.Unclaimed state id ∧
      ∀ found ∈ state.occurrences, found.id = id → found.scope = occurrence.scope)
    (ran : Feature.Scopes.behaveSubProcess ctx header payload entry scope state = .ok after) : inv after := by
  obtain ⟨opened, member, same, ⟨isOwned, element_, parent, uncalled⟩⟩ := entered
  have stands : scope ∈ Laws.State.scopeIds state := List.mem_map.mpr ⟨opened, member, same⟩
  rw [← named] at element_
  unfold Feature.Scopes.behaveSubProcess at ran
  simp only [bind, Except.bind] at ran
  split at ran
  · rename_i start chosen
    cases ran
    have names : ∀ element, Laws.State.names { element, scope, reserved := entry.inner } = entry.inner.toList := by
      simp [Laws.State.names]
    refine ops.begin _ _ holds stands rfl rfl (fun _ _ => ⟨opened, member, same, by rw [isOwned]; rfl⟩) ?_ ?_
      (entered_anchored member same element_ uncalled (innerStart?_child chosen) (fun found found_ held => ?_) rfl)
    · rw [names]
      cases entry.inner <;> simp
    · rw [names]
      exact fun id inside => ⟨(ready id inside).1, (ready id inside).2.1⟩
    · rw [(ready found.id (by simp [show entry.inner = some found.id from held])).2.2 found found_ rfl]
      exact parent
  · split at ran
    · cases ran
    · rename_i begun_ started
      split at ran
      · cases ran
      · cases ran
        exact implicitBegins_keeps ops _ _ holds ⟨opened, member, same, element_, uncalled⟩
          (implicitStart_children started)

/-! ## Cancellation

The cancellation lane's (P3) share: `State.clearInside` of a scope occurrence that stands in a well-formed state is a
`ClearsInside` transition, and an interrupting Event Sub-Process's arrival enters its Scope on the clearing of its
parent (`InterruptingStart`). A Terminate End's clearing is `Kernel.Feature.Propagation`'s, so `TerminateClears` is proved of
the registered hooks in `Kernel.Proofs.Cancellation.Registered`, from `Laws.Propagation.arriveThrow_terminate`. -/

/-- A clearing that keeps the instance identity is a `ClearsInside` transition: what `Laws.State.Cleared` keeps is what
lies outside `scope` or is kept, and it adds nothing. -/
theorem cleared_clears {before after : State} {scope : ScopeOccurrenceId} {keep : List OccurrenceId}
    (cleared : Laws.State.Cleared before after scope keep) (named : after.instanceId = before.instanceId) :
    ClearsInside before after scope keep where
  scopeStays entry member same := (cleared.scopes entry).mpr ⟨member, fun strictly => strictly.2 same⟩
  scopesOutside entry member outside := (cleared.scopes entry).mpr ⟨member, outside⟩
  occurrencesOutside occurrence member outside := (cleared.occurrences occurrence).mpr ⟨member, .inl outside⟩
  itemsOutside item member outside := (cleared.items item).mpr ⟨member, .inl outside⟩
  variablesOutside x entries held outside := (cleared.variables x entries).mpr ⟨held, fun strictly => outside strictly.1⟩
  variablesOwn entries held := (cleared.variables scope entries).mpr ⟨held, fun strictly => strictly.2 rfl⟩
  tokensOutside token member outside := (cleared.tokens token).mpr ⟨member, outside⟩
  scopesInside entry member strictly := absurd strictly ((cleared.scopes entry).mp member).2
  occurrencesInside occurrence member within :=
    ((cleared.occurrences occurrence).mp member).2.resolve_left (· within)
  itemsInside item member within := ((cleared.items item).mp member).2.resolve_left (· within)
  variablesInside x member strictly := by
    obtain ⟨entries, held⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp member)
    exact absurd strictly ((cleared.variables x entries).mp held).2
  tokensInside token member := ((cleared.tokens token).mp member).2
  noNewScopes _ member := cleared.scopesSubset member
  noNewOccurrences _ member := cleared.occurrencesSublist.subset member
  noNewItems _ member := cleared.openItemsSub.items member
  noNewVariables x entries held := ((cleared.variables x entries).mp held).1
  noIssue := cleared.counters
  issuedKept := cleared.issued
  instanceKept := named

/-- `State.clearInside` of a scope occurrence that stands in a well-formed state is a `ClearsInside` transition. -/
theorem clearInside_clears {program : Program} {s : State} {scope : ScopeOccurrenceId}
    (formed : Laws.State.WellFormed program s) (present : scope ∈ Laws.State.scopeIds s) (keep : List OccurrenceId) :
    ClearsInside s (s.clearInside le scope keep) scope keep :=
  cleared_clears (Laws.State.clearInside_cleared formed present keep) (Laws.State.clearInside_instanceId s scope keep)

/-- A queued signal leaves a `ClearsInside` transition one, since the transition reads no queued signal. -/
theorem clearsInside_signal {before after : State} {scope : ScopeOccurrenceId} {keep : List OccurrenceId}
    (clears : ClearsInside before after scope keep) (signal : Signal) :
    ClearsInside before (after.signal signal) scope keep := by
  rw [Laws.State.signal_eq]
  have same : (itemList ({ after with batchSignals := after.batchSignals ++ [signal] } : State).openItems) = itemList after.openItems :=
    Laws.State.items_congr rfl
  cases clears
  constructor <;> (try rw [same]) <;> assumption

/-- Recording the Error a handler handles leaves a `ClearsInside` transition one, since the transition does not read it. -/
theorem clearsInside_handling {before after : State} {scope : ScopeOccurrenceId} {keep : List OccurrenceId}
    (clears : ClearsInside before after scope keep) (failure : Option InstanceFailure) :
    ClearsInside before (after.handling failure) scope keep := by
  rw [Laws.State.handling_eq]
  cases clears
  constructor <;> assumption

theorem clearsInside_interrupt {before after : State} {scope : ScopeOccurrenceId} {keep : List OccurrenceId}
    (clears : ClearsInside before after scope keep) (cleared : ScopeOccurrenceId) :
    ClearsInside before (after.interrupt cleared) scope keep := by
  rw [Laws.State.interrupt_eq]
  cases clears
  constructor <;> assumption

/-- A state withdraws nothing of an interruption in `parent` that interrupts no host. -/
theorem withdraws_unchanged {s : State} {parent : ScopeOccurrenceId} (none_ : ∀ host, ¬ InterruptedHost s parent host) :
    WithdrawsHost s s parent where
  disarmed host held := absurd held (none_ host)
  itemsKept _ member _ := member
  noNewItems _ member := member
  begunKept _ member _ := member
  scopesKept := rfl

/-- `State.withdrawHost` of a well-formed state is a `WithdrawsHost` transition: the host it disarms is the one the
law names, and a called instance's root or an unowned scope occurrence has none. -/
theorem withdrawHost_withdraws {program : Program} {s : State} (formed : Laws.State.WellFormed program s)
    (scope : ScopeOccurrenceId) : WithdrawsHost s (s.withdrawHost scope) scope := by
  have owner : ∀ host, InterruptedHost s scope host ↔
      s.calledRoot scope = false ∧ (s.scopeOf? scope).bind (·.occurrence) = some host := by
    intro host
    constructor
    · rintro ⟨entry, member, rfl, facts⟩
      have found := Laws.State.scopeOf?_of_mem formed.distinct.scopesKeyed member
      rw [Laws.State.calledRoot_eq, found]
      simp [facts.1, facts.2]
    · rintro ⟨uncalled, owned⟩
      obtain ⟨entry, found, named⟩ := Option.bind_eq_some_iff.mp owned
      obtain ⟨member, same⟩ := Laws.State.scopeOf?_some found
      rw [Laws.State.calledRoot_eq, found] at uncalled
      exact ⟨entry, member, same, by simpa using uncalled, named⟩
  rw [Laws.State.withdrawHost_def]
  split
  · rename_i called
    exact withdraws_unchanged fun host held => by simp [((owner host).mp held).1] at called
  · rename_i uncalled
    split
    · rename_i host owned
      have only : ∀ other, InterruptedHost s scope other → other = host := fun other held => by
        have := ((owner other).mp held).2
        rw [owned] at this
        exact (Option.some.inj this).symm
      have attachedHost : ∀ item, item ∈ itemList (s.disarm host).openItems ↔
          item ∈ itemList s.openItems ∧ item.attachedTo ≠ some host := by
        intro item
        rw [Laws.State.disarm_eq formed.rangeKeyed formed.attached, Laws.State.mem_itemList_filter_val]
        simp
      exact {
        disarmed := fun other held item member => only other held ▸ ((attachedHost item).mp member).2
        itemsKept := fun item member free =>
          (attachedHost item).mpr ⟨member, free host ((owner host).mpr ⟨by simpa using uncalled, owned⟩)⟩
        noNewItems := fun _ member => Laws.State.disarm_items s host member
        begunKept := fun _ member begun => Laws.State.disarm_keeps_begun s host member begun
        scopesKept := Laws.State.scopes_congr (by rw [Laws.State.disarm_def]) }
    · rename_i unowned
      exact withdraws_unchanged fun host held => by
        have := ((owner host).mp held).2
        simp_all

/-- An interrupting Event Sub-Process's clearing (`Ctx.interruptInside`) of a scope occurrence that stands in a
well-formed state, keeping `keep`, is its interruption (§13.5.4, IMESP), whether its begin clears
(`enterSubProcess_interrupts`) or, where it stands its `asyncBefore` as a job, its firing does (R-06,
`Proofs.Step.registered_firingInterrupts`). Disarming keeps the state well-formed (`disarmed`). -/
theorem interruptInside_interrupts {ctx : Ctx} {state : State} {scope : ScopeOccurrenceId} {keep : List OccurrenceId}
    {handled : Option InstanceFailure} (formed : Laws.State.WellFormed ctx.program state)
    (disarmed : ∀ host, Laws.State.WellFormed ctx.program (state.disarm host))
    (present : scope ∈ Laws.State.scopeIds state) :
    InterruptingStart true scope keep state (ctx.interruptInside scope keep handled state) := by
  refine fun _ => ⟨_, withdrawHost_withdraws formed scope, ?_⟩
  have clears : ClearsInside (state.withdrawHost scope) ((state.withdrawHost scope).clearInside ctx.positionLe scope keep)
      scope keep := by
    rcases Laws.State.withdrawHost_cases state scope with same | ⟨host, same⟩ <;> rw [same]
    · exact clearInside_clears formed present _
    · exact clearInside_clears (disarmed host)
        (by rw [Laws.State.scopeIds, Laws.State.scopes_congr (by rw [Laws.State.disarm_def])]; exact present) _
  rw [Laws.Hooks.interruptInside_eq]
  dsimp only
  split <;> split
  · exact clearsInside_handling (clearsInside_interrupt clears _) _
  · exact clearsInside_handling clears _
  · exact clearsInside_interrupt clears _
  · exact clears

/-- An Event Sub-Process's entry of its occurrence, which stands in a well-formed state, enters its Scope on a state
that its start's interruption, as `Ctx.eventStart` reads it (`interrupting`), made from the arrival's: interrupting, the
withdrawal of the interrupted Sub-Process's boundaries and the clearing of the parent scope occurrence keeping the
handler's occurrence and its start Event's reservation (`InterruptingStart`); otherwise the arrival's state. Disarming
keeps the state well-formed (`disarmed`), which `Kernel.Laws.State.RemovalKeeps` proves. -/
theorem enterSubProcess_interrupts {ctx : Ctx} {header : Header} {payload : ScopePayload} {occurrence : Occurrence}
    {entry : ScopeEntry} {state after : State} {result : Option ScopeOccurrenceId} {start read : Subscription}
    {declared interrupting : Bool}
    (formed : Laws.State.WellFormed ctx.program state)
    (disarmed : ∀ host, Laws.State.WellFormed ctx.program (state.disarm host)) (member : occurrence ∈ state.occurrences)
    (kind : payload.kind = .eventSubProcess start declared)
    (started : ctx.eventStart payload = some (read, interrupting)) (unstood : ctx.program.standsParent header.id = false)
    (ran : Feature.Scopes.enterSubProcess ctx header payload occurrence entry state = .ok (after, result)) :
    ∃ cleared, InterruptingStart interrupting occurrence.scope (occurrence.id :: entry.inner.toList) state cleared ∧
      (interrupting = false → cleared = state) ∧
      Feature.Scopes.enter ctx header payload occurrence (.ok (Feature.Scopes.heldStart occurrence entry.inner cleared, none))
        cleared = .ok (after, result) := by
  unfold Feature.Scopes.enterSubProcess at ran
  rw [kind] at ran
  dsimp only at ran
  split at ran
  · cases ran
  · rw [started] at ran
    dsimp only at ran
    rw [unstood] at ran
    cases interrupting
    · exact ⟨state, (nomatch ·), fun _ => rfl, ran⟩
    · exact ⟨_, interruptInside_interrupts formed disarmed (formed.owned.occurrenceScopes occurrence member), (nomatch ·),
        ran⟩

/-- An Event Sub-Process whose start interrupts nothing as `Ctx.eventStart` reads it, a Compensation start whatever
its declared `isInterrupting` (`Feature.Subscriptions.startInterrupts`), enters its Scope on the arrival's state: its
arrival leaves everything in its parent scope occurrence as it was. -/
theorem enterSubProcess_uninterrupted {ctx : Ctx} {header : Header} {payload : ScopePayload} {occurrence : Occurrence}
    {entry : ScopeEntry} {state after : State} {result : Option ScopeOccurrenceId} {start read : Subscription}
    {declared : Bool} (kind : payload.kind = .eventSubProcess start declared)
    (started : ctx.eventStart payload = some (read, false))
    (ran : Feature.Scopes.enterSubProcess ctx header payload occurrence entry state = .ok (after, result)) :
    Feature.Scopes.enter ctx header payload occurrence (.ok (Feature.Scopes.heldStart occurrence entry.inner state, none))
      state = .ok (after, result) := by
  unfold Feature.Scopes.enterSubProcess at ran
  rw [kind] at ran
  dsimp only at ran
  split at ran
  · cases ran
  · rw [started] at ran
    exact ran

/-! ## Non-vacuity

The states of `Kernel.Laws.State`: the root scope 0 holds the Sub-Process occurrence 1, whose scope occurrence 2 holds
the waiting occurrence 3. -/

open Kernel.Laws.State (processRoot subScope subProcess innerTask outerTask innerItem outerItem rootScope childScope
  sample cleared sample_clears survivor_rejected terminating terminated terminate_clears rootScopes sampleScopes
  mem_rootScopes mem_sampleScopes)

/- The witnesses read their scopes and occurrences through the maps' list views. -/
attribute [local simp] Laws.State.scopes_eq Laws.State.occurrences_eq Laws.State.held_eq Laws.State.heldList_empty

def entering : State := { instanceId := "p", scopeMap := rootScopes, occurrenceMap := Laws.State.ofOccurrences [subProcess] }

def entered : State :=
  { entering with
    scopeMap := sampleScopes
    variables := (∅ : TreeMap ScopeOccurrenceId Variables compare).insert subScope (Variables.ofBindings [("x", .int 1 .unknown)]) }

theorem enters_fresh : Enters true subProcess [("x", .int 1 .unknown)] entering entered := fun _ =>
  ⟨childScope, by simp [entered], by simp [entering, rootScope, childScope, processRoot, subScope],
    rfl, by simp [childScope, subScope, processRoot, subProcess], by simp [entered, rootScope, childScope, subProcess],
    fun _ found => (Option.some.inj ((Std.ExtTreeMap.getElem?_insert_self (t := ∅)).symm.trans found)).symm⟩

def staleLocals : Variables := Variables.ofBindings [("x", .int 1 .unknown), ("old", .int 2 .unknown)]

/-- A re-entered Scope that still holds a local of an earlier occurrence is rejected. -/
theorem stale_local_rejected :
    ¬ Enters true subProcess [("x", .int 1 .unknown)] entering
      { entered with variables := (∅ : TreeMap ScopeOccurrenceId Variables compare).insert subScope staleLocals } := fun law => by
  obtain ⟨fresh, mem, rest⟩ := law rfl
  obtain ⟨_, owned, more⟩ := rest
  obtain ⟨_, _, inputs⟩ := more
  simp [entered, entering] at mem
  rcases mem with rfl | rfl
  · simp [rootScope, subProcess] at owned
  · have := congrArg (·["old"]?) (inputs staleLocals Std.ExtTreeMap.getElem?_insert_self)
    simp [staleLocals, Laws.State.ofBindings_eq] at this

def firstCount : ActivationCount := { processInstance := .named "p", element := ⟨"Sub"⟩, role := .element, count := 1 }

def counts : List ActivationCount := [firstCount]

theorem second_traversal : NextActivation (.named "p") ⟨"Sub"⟩ counts 2 :=
  ⟨by simp [counts, firstCount], fun none => absurd ⟨rfl, rfl, rfl⟩ (none firstCount (by simp [counts]))⟩

/-- Reusing the first traversal's activation is rejected. -/
theorem reused_activation_rejected : ¬ NextActivation (.named "p") ⟨"Sub"⟩ counts 1 := fun law => by
  have := law.1 firstCount (by simp [counts]) rfl rfl rfl
  simp [firstCount] at this

theorem first_traversal : NextActivation (.named "p") ⟨"Sub"⟩ [] 1 := ⟨by simp, fun _ => rfl⟩

theorem cleared_idle (kind : OpenKind) : Idle (cleared kind) subScope := by
  simp [Idle, Laws.State.allQueuedTokens, cleared, sample, outerTask, subProcess, outerItem, rootScope, childScope, processRoot, subScope]

/-- Completing a scope occurrence whose task still waits is rejected. -/
theorem busy_completes_rejected (kind : OpenKind) : ¬ CompletesWhenIdle (sample kind) subScope true := fun law =>
  ((law.1 rfl).2.1 (innerItem kind) (Laws.State.mem_sample_items.mpr (.inl rfl)) (by simp [innerItem])) rfl

theorem idle_completes (kind : OpenKind) : CompletesWhenIdle (cleared kind) subScope true :=
  ⟨fun _ => cleared_idle kind, fun _ => rfl⟩

def outFlow : FlowId := ⟨"AfterSub"⟩

def continued (kind : OpenKind) : State :=
  { cleared kind with scopeMap := rootScopes, batchTokens := [Token.flow outFlow processRoot none] }

theorem continues_once (kind : OpenKind) : ContinuesOnce subScope processRoot [outFlow] (cleared kind) (continued kind) :=
  fun _ => ⟨by simp [continued, rootScope, processRoot, subScope], [], none, rfl, by simp⟩

/-- Keeping the completed scope occurrence is rejected. -/
theorem keeps_completed_rejected (kind : OpenKind) :
    ¬ ContinuesOnce subScope processRoot [outFlow] (cleared kind) { continued kind with scopeMap := sampleScopes } :=
  fun law => (law (cleared_idle kind)).1 childScope (by simp) rfl

/-- Continuing the parent twice is rejected. -/
theorem continues_twice_rejected (kind : OpenKind) :
    ¬ ContinuesOnce subScope processRoot [outFlow] (cleared kind)
      -- guard-exception(3): two tokens on one flow, the doubled continuation this law rejects, not a constructor allowlist.
      { continued kind with batchTokens := [Token.flow outFlow processRoot none, Token.flow outFlow processRoot none] } := fun law => by
  obtain ⟨kept, _, split, keptOld⟩ := (law (cleared_idle kind)).2
  cases kept
  · simp [Laws.State.allQueuedTokens, continued, cleared, sample] at split
  · rename_i token _
    exact absurd (keptOld token (by simp)) (by simp [Laws.State.allQueuedTokens, cleared, sample])

theorem stale_rejected : StaleRejected false (.error (.rejected "unknown-user-task")) := fun _ => ⟨_, rfl⟩

/-- Applying a command to a completed occurrence is rejected. -/
theorem stale_applied_rejected (kind : OpenKind) : ¬ StaleRejected false (.ok (continued kind)) := fun law => by
  obtain ⟨_, same⟩ := law rfl
  simp at same

theorem terminate_witness (kind : OpenKind) : TerminateClears true subScope Laws.State.endKey (terminating kind) (terminated kind) :=
  fun _ => terminate_clears kind

/-- The reservation of a Timer boundary Event on `Sub`, in the root. -/
@[simp] def boundaryKey : OccurrenceId := { scope := processRoot, element := ⟨"Timer"⟩, ordinal := 0 }

/-- The Timer boundary's subscription, attached to the Sub-Process occurrence `subKey`. -/
def boundaryItem (kind : OpenKind) : OpenItem :=
  { id := ⟨boundaryKey, .subscription, 0⟩, position := 5, kind, element := ⟨"Timer"⟩, scope := processRoot,
    site := .boundary Laws.State.subKey }

/-- `sample` with the Sub-Process's boundary armed; the laws read only its scopes, occurrences and open items. -/
def withBoundary (kind : OpenKind) : State :=
  { sample kind with openItems := Laws.State.ofItems [innerItem kind, outerItem kind, boundaryItem kind] }

theorem mem_withBoundary_items {kind : OpenKind} {item : OpenItem} :
    item ∈ itemList (withBoundary kind).openItems ↔
      item = innerItem kind ∨ item = outerItem kind ∨ item = boundaryItem kind := by
  rw [withBoundary, Laws.State.mem_ofItems (by simp [innerItem, outerItem, boundaryItem])]; simp

theorem withBoundary_host {kind : OpenKind} : InterruptedHost (withBoundary kind) subScope Laws.State.subKey :=
  ⟨childScope, by simp [withBoundary, sample], rfl, rfl, rfl⟩

/-- Withdrawing the boundary yields `sample`. -/
theorem withBoundary_withdraws (kind : OpenKind) : WithdrawsHost (withBoundary kind) (sample kind) subScope where
  disarmed _ _ item member := by
    rcases Laws.State.mem_sample_items.mp member with rfl | rfl <;> simp [innerItem, outerItem]
  itemsKept item member free := by
    rcases mem_withBoundary_items.mp member with rfl | rfl | rfl
    · exact Laws.State.mem_sample_items.mpr (.inl rfl)
    · exact Laws.State.mem_sample_items.mpr (.inr rfl)
    · exact absurd (by simp [boundaryItem]) (free _ withBoundary_host)
  noNewItems item member := by
    rcases Laws.State.mem_sample_items.mp member with rfl | rfl <;> simp [mem_withBoundary_items]
  begunKept _ member _ := member
  scopesKept := rfl

/-- Keeping the boundary armed breaks `WithdrawsHost`, so the law demands its withdrawal. -/
theorem boundary_kept_rejected (kind : OpenKind) :
    ¬ WithdrawsHost (withBoundary kind) (withBoundary kind) subScope := fun withdraws =>
  withdraws.disarmed _ withBoundary_host (boundaryItem kind) (mem_withBoundary_items.mpr (.inr (.inr rfl))) (by simp [boundaryItem])

theorem interrupting_witness (kind : OpenKind) : InterruptingStart true subScope [] (withBoundary kind) (cleared kind) :=
  fun _ => ⟨_, withBoundary_withdraws kind, sample_clears kind⟩

/-- An interrupting start that leaves the parent's waiting task is rejected. -/
theorem interrupting_survivor_rejected (kind : OpenKind) :
    ¬ InterruptingStart true subScope [] (withBoundary kind) (sample kind) := fun law => by
  obtain ⟨_, _, clears⟩ := law rfl
  have := clears.occurrencesInside innerTask (by simp [sample]) (.refl _)
  simp at this

/-- An interrupting start that leaves the interrupted Sub-Process's boundary armed is rejected (CIB-INT-0044). -/
theorem interrupting_boundary_rejected (kind : OpenKind) :
    ¬ InterruptingStart true subScope [] (withBoundary kind)
      { cleared kind with openItems := Laws.State.ofItems [outerItem kind, boundaryItem kind] } :=
  fun law => by
    obtain ⟨_, withdraws, clears⟩ := law rfl
    have kept := clears.noNewItems (boundaryItem kind) (by
      rw [Laws.State.mem_ofItems (by simp [outerItem, boundaryItem])]; simp)
    exact withdraws.disarmed _ withBoundary_host _ kept (by simp [boundaryItem])

theorem non_interrupting_keeps (kind : OpenKind) : NonInterruptingStart false (sample kind) (sample kind) := fun _ =>
  ⟨fun _ mem => mem, fun _ mem => mem⟩

/-- A non-interrupting start that cancels the parent's waiting task is rejected. -/
theorem non_interrupting_cancels_rejected (kind : OpenKind) :
    ¬ NonInterruptingStart false (sample kind) (cleared kind) := fun law => by
  have := (law rfl).1 innerTask (by simp [sample])
  simp [cleared, innerTask, subProcess, outerTask] at this

/-- A Scope `Hooks.eventStart` of Scopes reads a start off is an Event Sub-Process with that start. -/
theorem eventStart_kind {payload : ScopePayload} {start : Subscription} {interrupting : Bool}
    (started : Feature.Scopes.eventStart payload = some (start, interrupting)) :
    payload.kind = .eventSubProcess start interrupting := by
  unfold Feature.Scopes.eventStart at started
  split at started
  · rename_i chosen
    cases started
    exact chosen
  all_goals cases started

/-- Scopes reads an Event Sub-Process's start and declared flag off its kind. -/
theorem eventStart_of_kind {payload : ScopePayload} {start : Subscription} {declared : Bool}
    (kind : payload.kind = .eventSubProcess start declared) :
    Feature.Scopes.eventStart payload = some (start, declared) := by
  unfold Feature.Scopes.eventStart
  rw [kind]

/-- A kind that carries a start subscription is an Event Sub-Process kind of it. -/
theorem eventSubProcess_of_start? {kind : ScopeKind} {start : Subscription} (started : kind.start? = some start) :
    ∃ interrupting, kind = .eventSubProcess start interrupting := by
  cases kind with
  | eventSubProcess carried interrupting =>
    simp only [Laws.IL.start?_eventSubProcess, Option.some.injEq] at started
    exact ⟨interrupting, by rw [started]⟩
  | embedded => simp [Laws.IL.start?_embedded] at started
  | transaction record => simp [Laws.IL.start?_transaction] at started

end Kernel.Laws.Scopes
