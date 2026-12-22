module

public import Kernel.Laws.State.Clear

/-! # Laws of the kernel state: issuing and beginning occurrences

What `WellFormed` keeps through the operations that number, issue and begin occurrences, stated over the fields alone:
a counter's step (`Activated`) and the begin of a request (`Begins`); `Kernel.Laws.State.Reserve` adds a reservation
and the start of one where it stands. `Kernel.Laws.State` shows `State.activate` and `State.beginOccurrence` make them;
this module reads no body. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.State

variable {program : Program}

open Kernel

/-! ## The running unit's next issue -/

/-- The issue table does not hold the running unit's next issue (`IssuerFresh.below`), which `State.issue` takes. -/
theorem IssuerFresh.next {s : State} (fresh : IssuerFresh s) : s.issued[Issue.fresh s.issuing s.issueNext]? = none := by
  cases held : s.issued[Issue.fresh s.issuing s.issueNext]? with
  | none => rfl
  | some slot => exact absurd (fresh.below _ slot held) (Nat.lt_irrefl _)

/-- Nor the issue after it, once the next is recorded: an item's key follows its position (`State.openItemKey`, DC13). -/
theorem IssuerFresh.next_succ {s : State} (fresh : IssuerFresh s) (slot : ClaimSlot) :
    (s.issued.insert (.fresh s.issuing s.issueNext) slot)[Issue.fresh s.issuing (s.issueNext + 1)]? = none := by
  rw [Std.ExtTreeMap.getElem?_insert]
  split
  · rename_i same
    have := Std.LawfulEqOrd.eq_of_compare same
    simp only [Issue.fresh.injEq, Nat.left_eq_add, Nat.succ_ne_self, and_false] at this
  · cases held : s.issued[Issue.fresh s.issuing (s.issueNext + 1)]? with
    | none => rfl
    | some slot' => exact absurd (fresh.below _ slot' held) (by omega)

/-- Recording an issue the table did not hold keeps every entry it held. -/
theorem TableGrows.insert {s t : State} {issue : Issue} {slot : ClaimSlot} (untabled : s.issued[issue]? = none)
    (issued : t.issued = s.issued.insert issue slot) : TableGrows s t := fun other held found => by
  rw [issued, Std.ExtTreeMap.getElem?_insert]
  split
  · rename_i same
    rw [← Std.LawfulEqOrd.eq_of_compare same, untabled] at found
    cases found
  · exact found

/-- An occurrence key issued as the running unit's next issue (`State.issueOccurrence`), the standing keys and the
counters unchanged: unissued before under a fresh issuer, issued after when its scope occurrence was, and every key
issued before stays issued. -/
theorem occurrence_next {before after : State} {scope : ScopeOccurrenceId} {element : ElementId}
    (keys : standingKeys after = standingKeys before) (ordinals : after.scopeOrdinals = before.scopeOrdinals)
    (counters : after.occurrenceOrdinals = before.occurrenceOrdinals)
    (issued : after.issued = before.issued.insert (.fresh before.issuing before.issueNext)
      (.occurrence { parent := scope, element })) :
    (IssuerFresh before → ¬ OccurrenceIssued before { scope, element, ordinal := .fresh before.issuing before.issueNext }) ∧
      (IssuerFresh before → ScopeIssued before scope →
        OccurrenceIssued after { scope, element, ordinal := .fresh before.issuing before.issueNext }) ∧
      (IssuerFresh before → OccurrenceGrows before after) := by
  refine ⟨fun fresh => occurrence_unissued fresh.next, fun fresh within => ⟨?_, ?_, ?_, ?_⟩,
    fun fresh => .of_same keys ordinals counters (.insert fresh.next issued)⟩
  · exact (ScopeGrows.of_same keys ordinals (.insert fresh.next issued)).issued within
  · intro _ committed; cases committed
  · intro _ committed; cases committed
  · intro unit index named
    cases named
    rw [issued, Std.ExtTreeMap.getElem?_insert_self]

/-- Taking the running unit's next issue (`State.issue`), the transitions unchanged, keeps a fresh issuer fresh. -/theorem IssuerFresh.issue {s t : State} {slot : ClaimSlot} (fresh : IssuerFresh s)
    (issued : t.issued = s.issued.insert (.fresh s.issuing s.issueNext) slot) (issuing : t.issuing = s.issuing)
    (issueNext : t.issueNext = s.issueNext + 1) (transitions : t.transitions = s.transitions) : IssuerFresh t := by
  refine ⟨fun issue held found => ?_, fun index held found => ?_, fun unit index held found => ?_⟩
  · rw [issued, Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · rename_i same
      exact ⟨_, _, (Std.LawfulEqOrd.eq_of_compare same).symm⟩
    · exact fresh.fresh _ _ found
  · rw [issued, issuing, Std.ExtTreeMap.getElem?_insert] at found
    rw [issueNext]
    split at found
    · rename_i same
      obtain ⟨-, rfl⟩ := Issue.fresh.inj (Std.LawfulEqOrd.eq_of_compare same)
      exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (fresh.below _ _ found)
  · rw [issued, Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · rename_i same
      obtain ⟨rfl, -⟩ := Issue.fresh.inj (Std.LawfulEqOrd.eq_of_compare same)
      exact .inr issuing.symm
    · exact (fresh.ran _ _ _ found).imp (transitions ▸ ·) (·.trans issuing.symm)

/-- Two issues in a row, an identity and then its order position (`State.enterScope`, DC25), keep the issuer fresh. -/
theorem IssuerFresh.issue_issue {s t : State} {first second : ClaimSlot} (fresh : IssuerFresh s)
    (issued : t.issued = (s.issued.insert (.fresh s.issuing s.issueNext) first).insert (.fresh s.issuing (s.issueNext + 1)) second)
    (issuing : t.issuing = s.issuing) (issueNext : t.issueNext = s.issueNext + 1 + 1) (transitions : t.transitions = s.transitions) :
    IssuerFresh t :=
  (fresh.issue (t := { s with issued := s.issued.insert (.fresh s.issuing s.issueNext) first, issueNext := s.issueNext + 1 })
    rfl rfl rfl rfl).issue issued issuing issueNext transitions

/-- Two issues in a row grow the issue table. -/
theorem TableGrows.insert_insert {s t : State} {first second : ClaimSlot} (fresh : IssuerFresh s)
    (issued : t.issued = (s.issued.insert (.fresh s.issuing s.issueNext) first).insert (.fresh s.issuing (s.issueNext + 1)) second) :
    TableGrows s t :=
  (TableGrows.insert fresh.next (t := { s with issued := s.issued.insert (.fresh s.issuing s.issueNext) first }) rfl).trans
    (.insert (fresh.next_succ first) issued)

/-! ## Counters -/

/-- `after`'s counters are `before`'s, and `a` is a fresh issue `after`'s table holds under the slot of `inst`,
`element` and `role`, which `before`'s table, under a well-formed issuer, does not: what `State.activate` does (K12g,
the commit numbers it). The issue is the running unit's, at or above its next index, so it follows every issue the unit
made before it and every unit that ran before (`Laws.MultiInstance.RanBefore`). -/
structure Activated (before after : State) (inst : InstanceName) (element : ElementId) (role : ActivationRole) (a : Issue) :
    Prop where
  activations : after.activations = before.activations
  tabled : after.issued[a]? = some (.activation { processInstance := inst, element, role })
  pending : ∃ index, before.issueNext ≤ index ∧ a = .fresh before.issuing index
  untabled : IssuerFresh before → before.issued[a]? = none
  grows : IssuerFresh before → TableGrows before after

/-- The first of two issues in a row stays in the table under the second. -/
theorem double_first (m : TreeMap Issue ClaimSlot compare) (unit : UnitKey) (n : Nat) (x y : ClaimSlot) :
    ((m.insert (.fresh unit n) x).insert (.fresh unit (n + 1)) y)[Issue.fresh unit n]? = some x := by
  have apart : compare (Issue.fresh unit (n + 1)) (Issue.fresh unit n) ≠ .eq := fun same => by
    have := (Issue.fresh.inj (Std.LawfulEqOrd.eq_of_compare same)).2; omega
  rw [Std.ExtTreeMap.getElem?_insert]
  simp only [apart, ite_false, Std.ExtTreeMap.getElem?_insert_self]

/-- `occurrence_next` for an occurrence key issued with one more issue after it (K12g: its activation). -/
theorem occurrence_next₂ {before after : State} {scope : ScopeOccurrenceId} {element : ElementId} {second : ClaimSlot}
    (keys : standingKeys after = standingKeys before) (ordinals : after.scopeOrdinals = before.scopeOrdinals)
    (counters : after.occurrenceOrdinals = before.occurrenceOrdinals)
    (issued : after.issued = (before.issued.insert (.fresh before.issuing before.issueNext)
      (.occurrence { parent := scope, element })).insert (.fresh before.issuing (before.issueNext + 1)) second) :
    (IssuerFresh before → ¬ OccurrenceIssued before { scope, element, ordinal := .fresh before.issuing before.issueNext }) ∧
      (IssuerFresh before → ScopeIssued before scope →
        OccurrenceIssued after { scope, element, ordinal := .fresh before.issuing before.issueNext }) ∧
      (IssuerFresh before → OccurrenceGrows before after) := by
  have first : (Issue.fresh before.issuing (before.issueNext + 1)) ≠ Issue.fresh before.issuing before.issueNext :=
    fun same => by have := (Issue.fresh.inj same).2; omega
  refine ⟨fun fresh => occurrence_unissued fresh.next, fun fresh within => ⟨?_, ?_, ?_, ?_⟩,
    fun fresh => .of_same keys ordinals counters (TableGrows.insert_insert fresh issued)⟩
  · exact (ScopeGrows.of_same keys ordinals (TableGrows.insert_insert fresh issued)).issued within
  · intro _ committed; cases committed
  · intro _ committed; cases committed
  · intro unit index named
    cases named
    have apart : compare (Issue.fresh before.issuing (before.issueNext + 1)) (Issue.fresh before.issuing before.issueNext) ≠ .eq :=
      fun same => first (Std.LawfulEqOrd.eq_of_compare same)
    rw [issued, Std.ExtTreeMap.getElem?_insert]
    simp only [apart, ite_false, Std.ExtTreeMap.getElem?_insert_self]


/-- Two issues in a row whose second is an activation of the slot of `inst`, `element` and `role`, the counters kept:
`State.reserve` and a fresh `State.beginOccurrence` (an occurrence's key, then its activation). -/
theorem Activated.of_issue_issue {before after : State} {first : ClaimSlot} {inst : InstanceName} {element : ElementId}
    {role : ActivationRole}
    (issued : after.issued = (before.issued.insert (.fresh before.issuing before.issueNext) first).insert
      (.fresh before.issuing (before.issueNext + 1)) (.activation { processInstance := inst, element, role }))
    (activations : after.activations = before.activations) :
    Activated before after inst element role (.fresh before.issuing (before.issueNext + 1)) where
  activations := activations
  tabled := by rw [issued, Std.ExtTreeMap.getElem?_insert_self]
  pending := ⟨_, Nat.le_succ _, rfl⟩
  untabled := fun fresh => by
    cases held : before.issued[Issue.fresh before.issuing (before.issueNext + 1)]? with
    | none => rfl
    | some slot => exact absurd (fresh.below _ slot held) (by omega)
  grows := fun fresh => TableGrows.insert_insert fresh issued

theorem Activated.keyed {before after : State} {inst : InstanceName} {element : ElementId} {role : ActivationRole} {a : Issue}
    (activated : Activated before after inst element role a) (keyed : ActivationsKeyed before) : ActivationsKeyed after := by
  exact keyed.congr activated.activations

/-- A counter step keeps every count. -/
theorem Activated.counted {before after : State} {inst : InstanceName} {element : ElementId} {role : ActivationRole} {a : Issue}
    (activated : Activated before after inst element role a) (issuer : IssuerFresh before) {k : OccurrenceKey}
    (counted : Counted before k) : Counted after k :=
  Counted.congr activated.activations (activated.grows issuer) counted

/-- The key a counter step numbers is new: no counted key carries its pending activation. -/
theorem Activated.fresh {before after : State} {inst : InstanceName} {element : ElementId} {role : ActivationRole} {a : Issue}
    (activated : Activated before after inst element role a) (issuer : IssuerFresh before) {k : OccurrenceKey}
    (counted : Counted before k) : k ≠ { processInstanceId := inst, element, activation := a, role } := fun same => by
  obtain ⟨index, -, rfl⟩ := activated.pending
  subst same
  have none := activated.untabled issuer
  simp only [Counted] at counted
  rw [none] at counted
  cases counted

/-! ## Beginning a request -/

/-- `begun` is the standing reservation `reserved` that the request names, begun in the scope occurrence its key leads
with, under its identity, element, activation and role; the counters do not move. -/
structure Reserved (before after : State) (request : BeginRequest) (begun reserved : Occurrence) : Prop where
  member : reserved ∈ before.occurrences
  named : request.reserved = some reserved.id
  placed : reserved.id.scope = request.scope
  id : begun.id = reserved.id
  element : begun.element = reserved.element
  activation : begun.activation = reserved.activation
  role : begun.role = reserved.role
  activations : after.activations = before.activations
  occurrenceOrdinals : after.occurrenceOrdinals = before.occurrenceOrdinals

/-- `begun` re-keys the standing reservation `reserved` the request names, begun in another scope occurrence than the
one its key leads with (DC26): its record and item counter go, and `begun` takes the running unit's next issue in the
request's scope occurrence, under the reservation's element, activation and role; the counters do not move. -/
structure Rekeyed (before after : State) (request : BeginRequest) (begun reserved : Occurrence) : Prop where
  member : reserved ∈ before.occurrences
  named : request.reserved = some reserved.id
  moved : reserved.id.scope ≠ request.scope
  fresh : IssuerFresh before → request.scope ∈ standingKeys before → ¬ OccurrenceIssued before begun.id
  issued : IssuerFresh before → ScopeIssued before request.scope → OccurrenceIssued after begun.id
  occurrenceGrows : IssuerFresh before → OccurrenceGrows before after
  element : begun.element = reserved.element
  activation : begun.activation = reserved.activation
  role : begun.role = reserved.role
  activations : after.activations = before.activations
  occurrenceOrdinals : after.occurrenceOrdinals = before.occurrenceOrdinals

/-- `begun` is fresh: no reservation the request names stands, its key was never issued before and is issued after,
it is of the requested element, and it is numbered under `role`. -/
structure Issued (before after : State) (request : BeginRequest) (role : ActivationRole) (begun : Occurrence) : Prop where
  unreserved : ∀ id, request.reserved = some id → ∀ occurrence ∈ before.occurrences, occurrence.id ≠ id
  fresh : IssuerFresh before → request.scope ∈ standingKeys before → ¬ OccurrenceIssued before begun.id
  issued : IssuerFresh before → ScopeIssued before request.scope → OccurrenceIssued after begun.id
  occurrenceGrows : IssuerFresh before → OccurrenceGrows before after
  element : begun.element = request.element
  roled : begun.role = role
  activated : Activated before after (before.instanceOf request.scope) request.element role begun.activation

/-- What `State.beginOccurrence` makes of `before`: the occurrence `begun` replaces the record of its identity, begun in
the request's scope occurrence and continuing as the request says, and its start is journalled under its key; it is the
reservation the request names, if that stands, re-keyed in the request's scope occurrence when its key leads with
another (DC26, which drops the reservation's record and item counter), or a fresh occurrence under a key never issued,
numbered under `role`. Nothing else changes. -/
structure Begins (before after : State) (request : BeginRequest) (role : ActivationRole) (sourceType : String)
    (begun : Occurrence) : Prop where
  /-- The begun occurrence is inserted under its key, in place of the record there and of the reservation the request
  names; the list view changes so up to order (`Begins.occurrences`). -/
  occurrenceMap : after.occurrenceMap =
    (before.occurrenceMap.filter fun _ o => o.id == begun.id || request.reserved != some o.id).insert begun.id begun
  started : after.draft.started =
    before.draft.started ++ [{ occurrence := key after begun
                               parent := before.parentKey (request.continuation.home?.getD request.scope), sourceType }]
  scope : begun.scope = request.scope
  isBegun : begun.begun = true
  source : (∃ reserved, Reserved before after request begun reserved) ∨
    (∃ reserved, Rekeyed before after request begun reserved) ∨ Issued before after request role begun
  scopeMap : after.scopeMap = before.scopeMap
  scopeOrdinals : after.scopeOrdinals = before.scopeOrdinals
  occurrenceOrdinals : after.occurrenceOrdinals = before.occurrenceOrdinals
  instances : ∀ x, after.instanceOf x = before.instanceOf x
  instanceId : after.instanceId = before.instanceId
  /-- The items stay; the item counters stay, or lose a re-keyed reservation's (DC26). -/
  itemMap : after.openItems = before.openItems ∧ (after.itemOrdinals = before.itemOrdinals ∨
    ∃ id, request.reserved = some id ∧ id ≠ begun.id ∧ after.itemOrdinals = before.itemOrdinals.erase id)
  tokens : allQueuedTokens after = allQueuedTokens before
  signals : allSignals after = allSignals before
  queues : QueuesKept before after
  variables : after.variables = before.variables
  journal : after.journal = before.journal
  transitions : after.transitions = before.transitions
  offerRounds : after.offerRounds = before.offerRounds := by rfl
  outboxes : after.outboxes = before.outboxes := by rfl
  issuing : after.issuing = before.issuing
  nextOrder : after.nextOrder = before.nextOrder := by rfl
  ended : after.draft.ended = before.draft.ended
  status : after.status = before.status
  failure : after.failure = before.failure
  slots : after.slots = before.slots
  continued : begun.continuation = request.continuation
  /-- The issue table only grows under a well-formed issuer, and a well-formed issuer stays one (DC12): a fresh key is
  the running unit's next issue (`State.issue`), which the table does not hold. -/
  table : IssuerFresh before → TableGrows before after
  /-- A fresh activation it issues names the request's process instance, which is tabled (KD5). -/
  slotsFrom : IssuerFresh before → IssuedBelow before → ∀ (issue : Issue) (slot : ActivationSlot), after.issued[issue]? = some (.activation slot) →
    before.issued[issue]? = some (.activation slot) ∨ NameTabled after slot.processInstance
  issuer : IssuerFresh before → IssuerFresh after
  queued : after.queuedTokens = before.queuedTokens := by rfl
  index : after.tokensIn = before.tokensIn := by rfl
  ownersIndex : after.owners = before.owners := by rfl
  attachedIndex : after.attached = before.attached := by rfl
  elementsIndex : after.elements = before.elements := by rfl
  calledIndex : after.calledIn = before.calledIn := by rfl
  /-- Every begun occurrence is keyed in the scope occurrence it begins in (DC26). -/
  keyed : begun.id.scope = request.scope
  /-- The begun occurrence is keyed under its element, as a standing reservation it begins is. -/
  elementKeyed : (∀ o ∈ before.occurrences, o.id.element = o.element) → begun.id.element = begun.element
  /-- A fresh order position of the begun occurrence is a standing reservation's, or its identity's issue, which the
  issue table records (DC25). -/
  positioned : ∀ unit index, begun.position = .fresh unit index →
    (∃ reserved ∈ before.occurrences, reserved.position = begun.position) ∨
      ∃ slot, after.issued[Issue.fresh unit index]? = some (.occurrence slot)
  /-- A begun occurrence under a committed key is the reservation the request names, begun where its key leads, with
  its order position and activation. -/
  committed : begun.id.ordinal.isFresh = false → ∃ reserved ∈ before.occurrences, reserved.id = begun.id ∧
    reserved.position = begun.position ∧ reserved.activation = begun.activation ∧ request.reserved = some reserved.id
  /-- A source the begun occurrence persists is the reservation's it begins (`Occurrence.released`), under its key where
  that is committed. -/
  released : ∀ source, begun.released = some source → ∃ reserved ∈ before.occurrences, reserved.released = some source ∧
    (begun.id.ordinal.isFresh = false → reserved.id = begun.id)

/-- Beginning moves no activation counter: a fresh activation is issued, and only the commit counts it (K12g). -/
theorem Begins.activations {before after : State} {request : BeginRequest} {role : ActivationRole} {sourceType : String}
    {begun : Occurrence} (begins : Begins before after request role sourceType begun) :
    after.activations = before.activations := by
  rcases begins.source with ⟨_, reserved⟩ | ⟨_, rekeyed⟩ | fresh
  · exact reserved.activations
  · exact rekeyed.activations
  · exact fresh.activated.activations

theorem Begins.scopes {before after : State} {request : BeginRequest} {role : ActivationRole} {sourceType : String}
    {begun : Occurrence} (begins : Begins before after request role sourceType begun) : after.scopes = before.scopes := by
  rw [scopes_eq, scopes_eq, begins.scopeMap]

theorem Begins.occurrencesKeyed {before after : State} {request : BeginRequest} {role : ActivationRole}
    {sourceType : String} {begun : Occurrence} (begins : Begins before after request role sourceType begun)
    (keyed : OccurrencesKeyed before.occurrenceMap) : OccurrencesKeyed after.occurrenceMap := by
  rw [begins.occurrenceMap]; exact occurrencesKeyed_insert (occurrencesKeyed_filter keyed _) begun

/-- An occurrence after a begin is an old one or the begun one. -/
theorem Begins.mem_occurrences {before after : State} {request : BeginRequest} {role : ActivationRole}
    {sourceType : String} {begun : Occurrence} (begins : Begins before after request role sourceType begun) {o : Occurrence}
    (member : o ∈ after.occurrences) : o ∈ before.occurrences ∨ o = begun := by
  rw [occurrences_eq, begins.occurrenceMap] at member
  exact (mem_occurrenceList_insert_sub member).imp_left fun old => (mem_occurrenceList_filter_val.mp old).1

/-- The begun occurrence stands after a begin. -/
theorem Begins.begun_mem {before after : State} {request : BeginRequest} {role : ActivationRole}
    {sourceType : String} {begun : Occurrence} (begins : Begins before after request role sourceType begun) :
    begun ∈ after.occurrences := by
  rw [occurrences_eq, begins.occurrenceMap]; exact mem_occurrenceList_insert_self

/-- The begun occurrence replaces the record of its identity and the reservation the request names, up to order. -/
theorem Begins.occurrences {before after : State} {request : BeginRequest} {role : ActivationRole}
    {sourceType : String} {begun : Occurrence} (begins : Begins before after request role sourceType begun)
    (keyed : OccurrencesKeyed before.occurrenceMap) :
    after.occurrences.Perm
      (before.occurrences.filter (fun o => o.id != begun.id && request.reserved != some o.id) ++ [begun]) := by
  rw [occurrences_eq, occurrences_eq, begins.occurrenceMap, occurrenceList_eq, occurrenceList_eq]
  refine (Keyed.values_insert_perm (occurrencesKeyed_filter keyed _) rfl).trans ?_
  rw [Keyed.values_filter_val, List.filter_filter]
  refine .of_eq (congrArg (· ++ [begun]) (List.filter_congr fun o _ => ?_))
  simp only [bne]
  generalize (o.id == begun.id) = same
  cases same <;> rfl

/-- A filter that drops one entry of a duplicate-free list and keeps the rest shortens it by one. -/
private theorem length_filter_drop {α : Type} {p : α → Bool} {x : α} :
    ∀ {l : List α}, l.Nodup → x ∈ l → p x = false → (∀ y ∈ l, y ≠ x → p y = true) → (l.filter p).length + 1 = l.length
  | [], _, member, _, _ => by cases member
  | y :: rest, nodup, member, drops, keeps => by
    rw [List.nodup_cons] at nodup
    rcases List.mem_cons.mp member with rfl | later
    · rw [List.filter_cons_of_neg (by simp [drops]), List.filter_eq_self.mpr fun z inside =>
        keeps z (List.mem_cons_of_mem _ inside) fun same => nodup.1 (same ▸ inside), List.length_cons]
    · have apart : y ≠ x := fun same => nodup.1 (same ▸ later)
      rw [List.filter_cons_of_pos (keeps y (List.mem_cons_self ..) apart), List.length_cons, List.length_cons,
        length_filter_drop nodup.2 later drops fun z inside => keeps z (List.mem_cons_of_mem _ inside)]

/-- The occurrences after a begin, counted: the begun one and those of `before` the begin keeps. -/
private theorem Begins.size_filter {before after : State} {request : BeginRequest} {role : ActivationRole}
    {sourceType : String} {begun : Occurrence} (begins : Begins before after request role sourceType begun)
    (keyed : OccurrencesKeyed before.occurrenceMap) :
    after.occurrenceMap.size =
      (before.occurrences.filter fun o => o.id != begun.id && request.reserved != some o.id).length + 1 := by
  have counted := (begins.occurrences keyed).length_eq
  rwa [List.length_append, List.length_singleton, occurrences_eq after, occurrenceList_eq, Keyed.length_values] at counted

private theorem occurrences_length (s : State) : s.occurrences.length = s.occurrenceMap.size := by
  rw [occurrences_eq, occurrenceList_eq, Keyed.length_values]

/-- **Multiplicity of a begin** (K0.14): the begin of a standing reservation the request names keeps the number of
occurrences: the begun occurrence takes the reservation's place, under its key or re-keyed (DC26), whose key no standing
occurrence held. -/
theorem Begins.size_reserved {before after : State} {request : BeginRequest} {role : ActivationRole}
    {sourceType : String} {begun : Occurrence} (formed : WellFormed program before)
    (begins : Begins before after request role sourceType begun) (stands : request.scope ∈ scopeIds before)
    (named : ∃ reserved ∈ before.occurrences, request.reserved = some reserved.id) :
    after.occurrenceMap.size = before.occurrenceMap.size := by
  have ids := formed.distinct.occurrences
  rw [begins.size_filter formed.distinct.occurrencesKeyed, ← occurrences_length]
  rcases begins.source with ⟨reserved, reservation⟩ | ⟨reserved, rekeyed⟩ | issued
  · refine length_filter_drop (Keyed.nodup_of_map ids) reservation.member (by simp [reservation.id])
      fun y inside other => ?_
    have apart : y.id ≠ reserved.id := fun same => other (nodup_map_eq ids inside reservation.member same)
    simp [reservation.id, reservation.named, apart, Ne.symm apart]
  · have unissued := rekeyed.fresh formed.issuer stands
    refine length_filter_drop (Keyed.nodup_of_map ids) rekeyed.member (by simp [rekeyed.named]) fun y inside other => ?_
    have apart : y.id ≠ reserved.id := fun same => other (nodup_map_eq ids inside rekeyed.member same)
    have fresh : y.id ≠ begun.id := fun same => unissued (same ▸ formed.issued.occurrences y inside)
    simp [rekeyed.named, fresh, Ne.symm apart]
  · obtain ⟨reserved, member, name⟩ := named
    exact absurd rfl (issued.unreserved reserved.id name reserved member)

/-- **Multiplicity of a begin** (K0.14): a begin that names no standing reservation adds one occurrence under a key
never issued, so it displaces none. -/
theorem Begins.size_fresh {before after : State} {request : BeginRequest} {role : ActivationRole}
    {sourceType : String} {begun : Occurrence} (formed : WellFormed program before)
    (begins : Begins before after request role sourceType begun) (stands : request.scope ∈ scopeIds before)
    (unnamed : ∀ o ∈ before.occurrences, request.reserved ≠ some o.id) :
    after.occurrenceMap.size = before.occurrenceMap.size + 1 := by
  rcases begins.source with ⟨reserved, reservation⟩ | ⟨reserved, rekeyed⟩ | issued
  · exact absurd reservation.named (unnamed reserved reservation.member)
  · exact absurd rekeyed.named (unnamed reserved rekeyed.member)
  have unissued := issued.fresh formed.issuer stands
  rw [begins.size_filter formed.distinct.occurrencesKeyed, List.filter_eq_self.mpr fun y inside => ?_, occurrences_length]
  have fresh : y.id ≠ begun.id := fun same => unissued (same ▸ formed.issued.occurrences y inside)
  simp [fresh, unnamed y inside]

/-- The item list stays: the item map does (`itemMap`). -/
theorem Begins.items {before after : State} {request : BeginRequest} {role : ActivationRole} {sourceType : String}
    {begun : Occurrence} (frame : Begins before after request role sourceType begun) : itemList after.openItems = itemList before.openItems :=
  items_congr frame.itemMap.1

/-- The begun occurrence takes a key no other occurrence it keeps and no start fact of `before` has: a reservation's
own, kept or re-keyed (DC26), or a fresh activation. -/
private theorem Begins.keyNew {before after : State} {request : BeginRequest} {role : ActivationRole}
    {sourceType : String} {begun : Occurrence} (formed : WellFormed program before)
    (begins : Begins before after request role sourceType begun) (stands : request.scope ∈ scopeIds before)
    (admitted : ∀ id ∈ names request, Startable before request.scope id ∧ Unclaimed before id) :
    (∀ occurrence ∈ before.occurrences, occurrence.id ≠ begun.id → request.reserved ≠ some occurrence.id →
        key before occurrence ≠ key before begun) ∧
      (∀ fact ∈ starts before, fact.occurrence ≠ key before begun) ∧ Counted after (key before begun) := by
  rcases begins.source with ⟨reserved, reservation⟩ | ⟨reserved, rekeyed⟩ | fresh
  · obtain ⟨_, facts⟩ := (admitted reserved.id (by simp only [names, reservation.named, Option.toList_some,
      List.cons_append, List.nil_append, List.mem_cons, Option.mem_toList, true_or])).1
    obtain ⟨unbegun, _, instance_, _⟩ := facts reserved reservation.member rfl
    have keyed : key before begun = key before reserved := by
      simp only [key, begins.scope, instance_ stands, reservation.element, reservation.activation, reservation.role]
    rw [keyed]
    refine ⟨fun occurrence inside other _ equal => other ?_,
      fun fact started => formed.reservations reserved reservation.member unbegun fact started, ?_⟩
    · have := nodup_map_eq formed.distinct.keys inside reservation.member equal
      rw [this, reservation.id]
    · exact (formed.occurrencesCounted reserved reservation.member).congr reservation.activations (begins.table formed.issuer)
  · obtain ⟨_, facts⟩ := (admitted reserved.id (by simp only [names, rekeyed.named, Option.toList_some,
      List.cons_append, List.nil_append, List.mem_cons, Option.mem_toList, true_or])).1
    obtain ⟨unbegun, _, instance_, _⟩ := facts reserved rekeyed.member rfl
    have keyed : key before begun = key before reserved := by
      simp only [key, begins.scope, instance_ stands, rekeyed.element, rekeyed.activation, rekeyed.role]
    rw [keyed]
    refine ⟨fun occurrence inside _ unnamed equal => unnamed ?_,
      fun fact started => formed.reservations reserved rekeyed.member unbegun fact started, ?_⟩
    · have := nodup_map_eq formed.distinct.keys inside rekeyed.member equal
      rw [this, rekeyed.named]
    · exact (formed.occurrencesCounted reserved rekeyed.member).congr rekeyed.activations (begins.table formed.issuer)
  · have keyed : key before begun =
        { processInstanceId := before.instanceOf request.scope, element := request.element,
          activation := begun.activation, role } := by
      simp only [key, begins.scope, fresh.element, fresh.roled]
    rw [keyed]
    refine ⟨fun occurrence inside _ _ => fresh.activated.fresh formed.issuer (formed.occurrencesCounted occurrence inside),
      fun fact started => fresh.activated.fresh formed.issuer (formed.counted fact started), ?_⟩
    obtain ⟨index, -, pending⟩ := fresh.activated.pending
    have tabled := fresh.activated.tabled
    rw [pending] at tabled ⊢
    exact tabled

/-- The begun identity is no other standing occurrence's, item's or claim's when it is fresh: a re-keyed reservation's
(DC26) and a fresh begin's were never issued. -/
private theorem Begins.freshNew {before after : State} {request : BeginRequest} {begun : Occurrence}
    (formed : WellFormed program before) (stands : request.scope ∈ scopeIds before)
    (fresh : IssuerFresh before → request.scope ∈ standingKeys before → ¬ OccurrenceIssued before begun.id)
    (grows : OccurrenceGrows before after) :
    (∀ item ∈ itemList before.openItems, item.id.occurrence ≠ begun.id ∧ item.attachedTo ≠ some begun.id) ∧
      (∀ occurrence ∈ before.occurrences, occurrence.id = begun.id → occurrence.begun = false) ∧
      (∀ other, Queued before other → begun.id ∉ names other) ∧ OccurrenceGrows before after := by
  refine ⟨fun item inside => ?_, fun occurrence inside equal => ?_, fun other queued named => ?_, grows⟩
  · obtain ⟨occurrence, held, same, _⟩ := formed.owned.itemOccurrences item inside
    refine ⟨fun equal => ?_, fun attached => ?_⟩
    · exact fresh formed.issuer stands (equal ▸ same ▸ formed.issued.occurrences occurrence held)
    · obtain ⟨host, hosted, same, _⟩ := formed.owned.attachments item inside _ attached
      exact fresh formed.issuer stands (same ▸ formed.issued.occurrences host hosted)
  · exact (fresh formed.issuer stands (equal ▸ formed.issued.occurrences occurrence inside)).elim
  · exact fresh formed.issuer stands ((formed.claimed.named other queued).2 _ named).1.1

/-- The begun occurrence's identity is no other standing occurrence's, item's or claim's: a reservation's is claimed by
nothing else, a re-keyed or fresh one was never issued. -/
private theorem Begins.idNew {before after : State} {request : BeginRequest} {role : ActivationRole}
    {sourceType : String} {begun : Occurrence} (formed : WellFormed program before)
    (begins : Begins before after request role sourceType begun) (stands : request.scope ∈ scopeIds before)
    (admitted : ∀ id ∈ names request, Startable before request.scope id ∧ Unclaimed before id) :
    (∀ item ∈ itemList before.openItems, item.id.occurrence ≠ begun.id ∧ item.attachedTo ≠ some begun.id) ∧
      (∀ occurrence ∈ before.occurrences, occurrence.id = begun.id → occurrence.begun = false) ∧
      (∀ other, Queued before other → begun.id ∉ names other) ∧ OccurrenceGrows before after := by
  rcases begins.source with ⟨reserved, reservation⟩ | ⟨_, rekeyed⟩ | issuedFresh
  · obtain ⟨⟨_, facts⟩, unclaimed⟩ := admitted reserved.id (by simp only [names, reservation.named, Option.toList_some,
      List.cons_append, List.nil_append, List.mem_cons, Option.mem_toList, true_or])
    obtain ⟨_, free, _⟩ := facts reserved reservation.member rfl
    refine ⟨reservation.id ▸ free, fun occurrence inside equal => ?_, reservation.id ▸ unclaimed.1,
      .of_same (congrArg (List.map ScopeOccurrence.id) begins.scopes) begins.scopeOrdinals reservation.occurrenceOrdinals
        (begins.table formed.issuer)⟩
    have := nodup_map_eq formed.distinct.occurrences inside reservation.member (equal.trans reservation.id)
    exact this ▸ (facts reserved reservation.member rfl).1
  · exact Begins.freshNew formed stands rekeyed.fresh (rekeyed.occurrenceGrows formed.issuer)
  · exact Begins.freshNew formed stands issuedFresh.fresh (issuedFresh.occurrenceGrows formed.issuer)

/-- The begin of an admitted request in a scope occurrence that stands keeps a state well-formed, when a fresh
occurrence of an Event numbers under the element role and a fresh body is of an element with a Multi-Instance
envelope, and whose busy index counts it (`Kernel.Laws.State.beginOccurrence_busy`). -/
theorem Begins.wellFormed {before after : State} {request : BeginRequest} {role : ActivationRole}
    {sourceType : String} {begun : Occurrence} (formed : WellFormed program before)
    (begins : Begins before after request role sourceType begun) (stands : request.scope ∈ scopeIds before)
    (admitted : ∀ id ∈ names request, Startable before request.scope id ∧ Unclaimed before id)
    (roled : ((program.element? request.element).bind (·.event?)).isSome = true → role = .element ∨ role = .job)
    (bodied : role = .multiInstanceBody →
      (((program.element? request.element).bind (·.envelope?)).bind (·.multiInstance)).isSome = true)
    (covered : BeginCovered before request) (busy : BusyCounted after) (busyCompact : BusyCompact after) (reach : ReachCounted after)
    (refs : KeysApart (key before) after.occurrenceMap → RefsBy (key before) after.refs after.occurrenceMap) :
    WellFormed program after := by
  have keys : ∀ occurrence, key after occurrence = key before occurrence := fun _ => key_congr (begins.instances _)
  have grows : ScopeGrows before after :=
    .of_same (congrArg (List.map ScopeOccurrence.id) begins.scopes) begins.scopeOrdinals (begins.table formed.issuer)
  obtain ⟨keyNew, factNew, keyCounted⟩ := begins.keyNew formed stands admitted
  obtain ⟨itemsFree, unbegunOnly, unclaimed, issued⟩ := begins.idNew formed stands admitted
  have counters : ∀ k, Counted before k → Counted after k := fun k counted => by
    rcases begins.source with ⟨_, reservation⟩ | ⟨_, rekeyed⟩ | fresh
    · exact counted.congr reservation.activations (begins.table formed.issuer)
    · exact counted.congr rekeyed.activations (begins.table formed.issuer)
    · exact fresh.activated.counted formed.issuer counted
  -- The begun identity was issued: a standing reservation's, or a fresh key.
  have scopeIssued : ScopeIssued before request.scope := by
    obtain ⟨standing, member, named⟩ := List.mem_map.mp stands
    exact named ▸ formed.issued.scopes standing member
  have begunBelow : OccurrenceIssued after begun.id := by
    rcases begins.source with ⟨reserved, reservation⟩ | ⟨_, rekeyed⟩ | fresh
    · exact reservation.id ▸ issued _ (formed.issued.occurrences reserved reservation.member)
    · exact rekeyed.issued formed.issuer scopeIssued
    · exact fresh.issued formed.issuer scopeIssued
  -- No queued arming hangs on the begun occurrence: a reservation is unbegun, a fresh identity was never issued.
  have unarmed : ∀ host, OccurrenceIssued before host →
      (∀ found ∈ before.occurrences, found.id = host → found.begun = true) → begun.id ≠ host :=
    fun host below armed same => by
    rcases begins.source with ⟨reserved, reservation⟩ | ⟨_, rekeyed⟩ | fresh
    · have := armed reserved reservation.member (reservation.id ▸ same)
      simp only [unbegunOnly reserved reservation.member reservation.id.symm, Bool.false_eq_true] at this
    · exact rekeyed.fresh formed.issuer stands (same ▸ below)
    · exact fresh.fresh formed.issuer stands (same ▸ below)
  -- The reservation the request names is unbegun and holds no item: a re-keyed one goes (DC26).
  have named : ∀ occurrence ∈ before.occurrences, request.reserved = some occurrence.id →
      occurrence.begun = false ∧
        ∀ item ∈ itemList before.openItems, item.id.occurrence ≠ occurrence.id ∧ item.attachedTo ≠ some occurrence.id :=
    fun occurrence member same => by
      obtain ⟨unbegun, free, _⟩ := (admitted occurrence.id (by simp only [names, same, Option.toList_some,
          List.cons_append, List.nil_append, List.mem_cons, Option.mem_toList, true_or])).1.2 occurrence member rfl
      exact ⟨unbegun, free⟩
  have perm := begins.occurrences formed.distinct.occurrencesKeyed
  have kept : ∀ occurrence ∈ after.occurrences, occurrence ≠ begun → occurrence ∈ before.occurrences ∧
      occurrence.id ≠ begun.id ∧ request.reserved ≠ some occurrence.id := fun occurrence member other => by
    rcases List.mem_append.mp (perm.mem_iff.mp member) with old | new
    · obtain ⟨inside, differs⟩ := List.mem_filter.mp old
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at differs
      exact ⟨inside, differs⟩
    · exact absurd (List.mem_singleton.mp new) other
  have members : ∀ occurrence ∈ after.occurrences, occurrence = begun ∨
      (occurrence ∈ before.occurrences ∧ occurrence.id ≠ begun.id ∧ request.reserved ≠ some occurrence.id) :=
      fun occurrence member => by
    by_cases same : occurrence = begun
    · exact .inl same
    · exact .inr (kept occurrence member same)
  have begunIn : begun ∈ after.occurrences := perm.mem_iff.mpr (by simp only [List.mem_append, List.mem_filter,
      bne_self_eq_false, Bool.false_and, Bool.false_eq_true, and_false, List.mem_cons, List.not_mem_nil, or_false,
      or_true])
  have startsAfter : starts after = starts before ++ [{
      occurrence := key after begun, parent := before.parentKey (request.continuation.home?.getD request.scope), sourceType }] := by
    simp only [starts, begins.transitions, begins.started, List.append_assoc]
  -- An occurrence `before` held that is not the begun one stands after it.
  have stays : ∀ occurrence ∈ before.occurrences, occurrence.id ≠ begun.id → request.reserved ≠ some occurrence.id →
      occurrence ∈ after.occurrences :=
    fun occurrence member differs unnamed => by
      exact perm.mem_iff.mpr (List.mem_append_left _ (List.mem_filter.mpr ⟨member, by simpa only [Bool.and_eq_true,
          bne_iff_ne, ne_eq, differs, not_false_eq_true, true_and] using unnamed⟩))
  have housed : ∀ occurrence ∈ after.occurrences, occurrence.scope ∈ scopeIds after := fun occurrence member => by
    rw [scopeIds, begins.scopes]
    rcases members occurrence member with rfl | ⟨old, _⟩
    · exact begins.scope ▸ stands
    · exact formed.owned.occurrenceScopes occurrence old
  have distinctAfter : Distinct after := by
    refine ⟨begins.occurrencesKeyed formed.distinct.occurrencesKeyed, begins.itemMap.1 ▸ formed.distinct.items,
      begins.scopeMap ▸ formed.distinct.scopesKeyed, ?_⟩
    · rw [funext keys, (perm.map _).nodup_iff, List.map_append, List.nodup_append]
      refine ⟨formed.distinct.keys.sublist (List.filter_sublist.map _), by simp only [List.map_cons, List.map_nil,
          List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self], ?_⟩
      intro k old other new
      obtain ⟨occurrence, inside, named⟩ := List.mem_map.mp old
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at new
      subst named new
      obtain ⟨member, differs⟩ := List.mem_filter.mp inside
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at differs
      exact keyNew occurrence member differs.1 differs.2
  refine ⟨?issued, ?distinct, ?startedOnce, ?activations, ?reservations, ?owned, ?rooted,
    ?failure, ?queue, ?counted, ?occurrencesCounted, ?ownedBelow, ?claimed, ?settled, ?attachedReserved, ?typed,
    ?worked, ?roles, ?raises, ?bodyRoles, ?itemRoles, ?issuer, ?busy, ?busyCompact, ?indexes, ?tokensIn, ?owners, ?attached, ?elements, ?holders, ?registryCompact,
    ?retainedIn, ?resumes, ?reach, ?called, ?refs, ?triggers, ?parkedTargets, ?parkedArrived, ?parkedIndexed, ?rounds, ?queues, ?covered, ?sited, ?innerStarted, ?stagedItems, ?startsPlaced, ?instancesStand, ?exits, ?resumesEvent⟩
  case startsPlaced =>
    exact formed.startsPlaced.congr begins.scopeMap (by rw [begins.slots]) fun _ member => items_same member begins.itemMap.1
  case instancesStand => exact formed.instancesStand.congr begins.scopeMap (by rw [begins.slots])
  case exits => exact formed.exits.same begins.scopes begins.signals (by rw [begins.slots]) grows
  case resumesEvent => exact formed.resumesEvent.same begins.signals (by rw [begins.slots])
  case stagedItems =>
    refine formed.stagedItems.transport (fun occurrence member holds => ?_) fun _ member => items_same member begins.itemMap.1
    rcases members occurrence member with rfl | ⟨old, _⟩
    · simp [StagedInstance, begins.isBegun] at holds
    · exact old
  case innerStarted =>
    exact fun other queued id named found member same => by
      have queuedBefore : Queued before other := by simpa only [Queued, begins.signals, begins.tokens] using queued
      rcases members found member with rfl | ⟨old, _⟩
      · exact absurd (same ▸ (List.mem_append_right _ named : id ∈ names other)) (unclaimed other queuedBefore)
      · exact formed.innerStarted other queuedBefore id named found old same
  case queues => exact formed.queues.ofKept begins.queues begins.outboxes begins.transitions
  case covered =>
    have table := begins.table formed.issuer
    have queuedOld : ∀ request, Queued after request → Queued before request := fun _ queued =>
      queued.imp (fun member => begins.signals ▸ member) fun member => begins.tokens ▸ member
    have itemsOld : ∀ item ∈ itemList after.openItems, item ∈ itemList before.openItems := fun _ member =>
      begins.items ▸ member
    have standing : standingKeys after = standingKeys before := by rw [standingKeys, standingKeys, begins.scopes]
    refine ⟨fun entry member => formed.covered.scopes entry (begins.scopes ▸ member), fun o member committed => ?_,
      fun o member => ?_, fun o member unit index isFresh => ?_, fun o member source named => ?_,
      fun item member unit index isFresh => table _ _ (formed.covered.itemPositions item (itemsOld item member) unit index isFresh),
      fun item member => formed.covered.items item (itemsOld item member), fun k v found => ?_,
      fun k v found => ?_, fun k v found => ?_, fun request queued => (formed.covered.begins request (queuedOld request queued)).grow
        grows issued,
      formed.covered.runsStanding.keep (fun _ member => begins.slots ▸ member)
        (fun _ member => by show _ ∈ standingKeys after; rw [standing]; exact member),
      formed.covered.resumesIssued.grow grows (fun _ member => begins.slots ▸ member),
      fun run member => counters _ (formed.covered.runTriggers run (begins.slots ▸ member)),
      formed.covered.records.keep table grows issued (fun _ member => begins.slots ▸ member)
        (fun _ _ member => begins.slots ▸ member) (Nat.le_of_eq begins.nextOrder.symm),
      by rw [begins.slots]; exact formed.covered.committed⟩
    · rcases members o member with rfl | ⟨old, _⟩
      · obtain ⟨reserved, inside, same, ⟨position, activation, named⟩⟩ := begins.committed committed
        obtain ⟨positioned, activated, -⟩ := formed.covered.occurrences reserved inside (same ▸ committed)
        refine ⟨position ▸ positioned, activation ▸ activated, ?_⟩
        rw [begins.continued]
        exact covered.2 (by rw [named]; rfl)
      · exact formed.covered.occurrences o old committed
    · rcases members o member with rfl | ⟨old, _⟩
      · rw [begins.continued]
        exact covered.1.grow grows issued
      · exact (formed.covered.continuations o old).grow grows issued
    · rcases members o member with rfl | ⟨old, _⟩
      · rcases begins.source with ⟨reserved, reservation⟩ | ⟨reserved, rekeyed⟩ | fresh
        · obtain ⟨slot, tabled⟩ := formed.covered.activations reserved reservation.member unit index
            (reservation.activation ▸ isFresh)
          exact ⟨slot, table _ _ tabled⟩
        · obtain ⟨slot, tabled⟩ := formed.covered.activations reserved rekeyed.member unit index
            (rekeyed.activation ▸ isFresh)
          exact ⟨slot, table _ _ tabled⟩
        · exact ⟨_, isFresh ▸ fresh.activated.tabled⟩
      · obtain ⟨slot, tabled⟩ := formed.covered.activations o old unit index isFresh
        exact ⟨slot, table _ _ tabled⟩
    · have grown : ∀ {o : Occurrence}, o ∈ before.occurrences → o.released = some source →
          (o.id.ordinal.isFresh = false → source.activation.isFresh = false) ∧ ∀ unit index,
            source.activation = .fresh unit index → ∃ slot, after.issued[Issue.fresh unit index]? = some (.activation slot) :=
        fun {o} held named => by
          obtain ⟨settled, tabled⟩ := formed.covered.released o held source named
          exact ⟨settled, fun unit index isFresh => let ⟨slot, kept⟩ := tabled unit index isFresh; ⟨slot, table _ _ kept⟩⟩
      rcases members o member with rfl | ⟨old, _⟩
      · obtain ⟨reserved, inside, persisted, same⟩ := begins.released source named
        exact ⟨fun committed => (grown inside persisted).1 (same committed ▸ committed), (grown inside persisted).2⟩
      · exact grown old named
    · rw [begins.slots] at found
      obtain ⟨same, inside, below⟩ := formed.covered.held k v found
      exact ⟨same, standing ▸ inside, issued _ below⟩
    · rw [begins.slots] at found
      obtain ⟨inside, parent⟩ := formed.covered.bodies k v found
      exact ⟨standing ▸ inside, fun entry member named => parent entry (begins.scopes ▸ member) named⟩
    · rw [begins.slots] at found ⊢
      exact formed.covered.touched k v found
  case issued =>
    exact ⟨fun occurrence member => by
        rcases members occurrence member with rfl | ⟨old, _⟩
        · exact begunBelow
        · exact issued _ (formed.issued.occurrences occurrence old),
      fun item member => by
        have member' := begins.items ▸ member
        obtain ⟨owner, below, tabled⟩ := formed.issued.items item member'
        refine ⟨owner, fun ⟨found, present, same⟩ n committed => ?_,
          fun unit index fresh => (begins.table formed.issuer) _ _ (tabled unit index fresh)⟩
        rcases members found present with rfl | ⟨old, _, unnamed⟩
        · exact absurd same.symm (itemsFree item member').1
        · rcases begins.itemMap.2 with ordinals | ⟨id, reserved, _, erased⟩
          · rw [ordinals]; exact below ⟨found, old, same⟩ n committed
          · rw [erased, getD_erase_ne fun equal => unnamed (by rw [reserved, same, equal])]
            exact below ⟨found, old, same⟩ n committed,
      fun entry member => grows.issued (formed.issued.scopes entry (begins.scopes ▸ member)),
      formed.issued.positionsKept (fun _ member => begins.scopes ▸ member) (begins.table formed.issuer),
      fun occurrence member unit index fresh => by
        rcases members occurrence member with rfl | ⟨old, _⟩
        · rcases begins.positioned unit index fresh with ⟨reserved, inside, same⟩ | tabled
          · obtain ⟨slot, held⟩ := formed.issued.occurrencePositions reserved inside unit index (same.trans fresh)
            exact ⟨slot, (begins.table formed.issuer) _ _ held⟩
          · exact tabled
        · obtain ⟨slot, held⟩ := formed.issued.occurrencePositions occurrence old unit index fresh
          exact ⟨slot, (begins.table formed.issuer) _ _ held⟩,
      formed.issued.namesKept (fun _ member => begins.scopes ▸ member) (begins.table formed.issuer),
      formed.issued.slotsGrow (begins.table formed.issuer) (begins.slotsFrom formed.issuer formed.issued)⟩
  case distinct => exact distinctAfter
  case refs =>
    have apartAfter : KeysApart (key before) after.occurrenceMap := by
      have := distinctAfter.apart
      rwa [funext keys] at this
    exact (refs apartAfter).congr (fun _ => rfl) fun _ o _ => keys o
  case startedOnce =>
    unfold StartedOnce
    rw [startsAfter, List.map_append, List.nodup_append]
    refine ⟨formed.startedOnce, by simp only [List.map_cons, List.map_nil, List.nodup_cons, List.not_mem_nil,
        not_false_eq_true, List.nodup_nil, and_self], ?_⟩
    intro k old other new
    obtain ⟨fact, inside, named⟩ := List.mem_map.mp old
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at new
    subst named new
    rw [keys]
    exact factNew fact inside
  case activations =>
    rcases begins.source with ⟨_, reservation⟩ | ⟨_, rekeyed⟩ | fresh
    · exact formed.activations.congr reservation.activations
    · exact formed.activations.congr rekeyed.activations
    · exact fresh.activated.keyed formed.activations
  case reservations =>
    exact fun occurrence member unbegun fact started => by
      rcases members occurrence member with rfl | ⟨old, differs, unnamed⟩
      · simp only [begins.isBegun, Bool.true_eq_false] at unbegun
      · rw [startsAfter] at started
        rw [keys]
        rcases List.mem_append.mp started with earlier | new
        · exact formed.reservations occurrence old unbegun fact earlier
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at new
          subst new
          intro same
          exact keyNew occurrence old differs unnamed (by rw [← same, keys])
  case owned =>
    exact {
      occurrenceScopes := housed
      itemScopes := fun item member => by
        simpa only [scopeIds, begins.scopes, List.mem_map] using formed.owned.itemScopes item (begins.items ▸ member)
      itemOccurrences := fun item member => by
        rw [begins.items] at member
        obtain ⟨occurrence, inside, same, rest⟩ := formed.owned.itemOccurrences item member
        exact ⟨occurrence, stays occurrence inside (same ▸ (itemsFree item member).1)
          (fun reserved => ((named occurrence inside reserved).2 item member).1 same.symm), same, rest⟩
      attachments := fun item member host attached => by
        rw [begins.items] at member
        obtain ⟨occurrence, inside, same, rest⟩ := formed.owned.attachments item member host attached
        refine ⟨occurrence, stays occurrence inside (fun equal => (itemsFree item member).2 ?_)
          (fun reserved => ((named occurrence inside reserved).2 item member).2 ?_), same, rest⟩
        · rw [attached, ← same, equal]
        · rw [attached, ← same]
      scopeOwners := fun entry member owner owned => by
        rw [begins.scopes] at member
        obtain ⟨occurrence, inside, same, begunFlag⟩ := formed.owned.scopeOwners entry member owner owned
        refine ⟨occurrence, stays occurrence inside (fun hit => ?_) (fun reserved => ?_), same, begunFlag⟩
        · simp only [unbegunOnly occurrence inside hit, Bool.false_eq_true] at begunFlag
        · simp only [(named occurrence inside reserved).1, Bool.false_eq_true] at begunFlag
      variableScopes := by simpa only [begins.variables, scopeIds, begins.scopes, List.mem_map] using formed.owned.variableScopes
      tokenScopes := by simpa only [begins.tokens, scopeIds, begins.scopes, List.mem_map] using formed.owned.tokenScopes
      occurrenceKeys := fun occurrence member => by
        rcases members occurrence member with rfl | ⟨old, _, _⟩
        · rw [begins.keyed, begins.scope]
        · exact formed.owned.occurrenceKeys occurrence old
      occurrenceElements := fun occurrence member => by
        rcases members occurrence member with rfl | ⟨old, _, _⟩
        · exact begins.elementKeyed formed.owned.occurrenceElements
        · exact formed.owned.occurrenceElements occurrence old
      parkedScopes := by simpa only [begins.slots, scopeIds, begins.scopes, List.mem_map] using formed.owned.parkedScopes }
  case rooted =>
    obtain ⟨present, parentless, reach⟩ := formed.rooted
    refine ⟨by simpa only [scopeIds, begins.scopes, List.mem_map] using present, by simpa only [begins.scopes,
        ScopeOccurrence.parent_eq] using parentless, ?_⟩
    intro scope member
    exact Within.congr begins.scopes (reach scope (begins.scopes ▸ member))
  case failure => simpa only [FailureRecorded, begins.failure, begins.status] using formed.failure
  case queue =>
    have queue := formed.queue
    refine ⟨fun status failure queued => queue.ends status failure (begins.signals ▸ queued), fun id leave writes rule queued => ?_, fun scope activity trigger leave resume queued =>
        (queue.compensates scope activity trigger leave resume (begins.signals ▸ queued)).keep grows counters issued,
      fun raised origin queued => (queue.cancels raised origin (begins.signals ▸ queued)).keep grows counters
        fun x _ stands => ⟨by simpa only [scopeIds, begins.scopes] using stands, begins.instances x⟩,
      fun id fired queued => (queue.fires id fired (begins.signals ▸ queued)).imp_left fun sound =>
        sound.keep (begins.table formed.issuer) fun _ member _ => .inl (items_same member begins.itemMap.1)⟩
    · obtain ⟨named, unstaged⟩ := queue.completes id leave writes rule (begins.signals ▸ queued)
      refine ⟨issued _ named, fun occurrence member same holds => ?_⟩
      rcases members occurrence member with rfl | ⟨old, _⟩
      · simp [StagedInstance, begins.isBegun] at holds
      · exact unstaged occurrence old same holds
  case counted =>
    exact fun fact started => by
      rw [startsAfter] at started
      rcases List.mem_append.mp started with earlier | new
      · exact counters _ (formed.counted fact earlier)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at new
        subst new
        simpa only [keys] using keyCounted
  case occurrencesCounted =>
    exact fun occurrence member => by
      rw [keys]
      rcases members occurrence member with rfl | ⟨old, _⟩
      · exact keyCounted
      · exact counters _ (formed.occurrencesCounted occurrence old)
  case ownedBelow =>
    exact fun entry member occurrence inside owned => by
      rw [begins.scopes] at member
      rcases members occurrence inside with rfl | ⟨old, _⟩
      · obtain ⟨owner, held, named, begunFlag⟩ := formed.owned.scopeOwners entry member _ owned
        simp only [unbegunOnly owner held named, Bool.false_eq_true] at begunFlag
      · exact formed.ownedBelow entry member occurrence old owned
  case claimed =>
    exact {
      attached := fun item member attached reserved other inside same => by
        obtain ⟨found, held, named, unbegun⟩ := reserved
        rcases members found held with rfl | ⟨old, _⟩
        · simp only [begins.isBegun, Bool.true_eq_false] at unbegun
        · exact formed.claimed.attached item (begins.items ▸ member) attached ⟨found, old, named, unbegun⟩ other
            (begins.items ▸ inside) same
      named := fun other queued => by
        have queuedBefore : Queued before other := by simpa only [Queued, begins.signals, begins.tokens] using queued
        obtain ⟨nodup, beginnable⟩ := formed.claimed.named other queuedBefore
        refine ⟨nodup, fun id named => ?_⟩
        obtain ⟨⟨below, facts⟩, fits⟩ := beginnable id named
        refine ⟨⟨issued _ below, fun occurrence member same => ?_⟩, fun occurrence member same staged => ?_⟩
        rotate_left
        · rcases members occurrence member with rfl | ⟨old, _⟩
          · simp [StagedInstance, begins.isBegun] at staged
          · exact fits occurrence old same staged
        rcases members occurrence member with rfl | ⟨old, _⟩
        · exact absurd (same ▸ named) (unclaimed other queuedBefore)
        · obtain ⟨unbegun, free, instance_, unjob⟩ := facts occurrence old same
          refine ⟨unbegun, by simpa only [begins.items, ne_eq] using free, fun present => ?_, unjob⟩
          rw [begins.instances, begins.instances]
          exact instance_ (by simpa only [scopeIds, List.mem_map, begins.scopes] using present)
      signalsApart := by simpa only [begins.signals] using formed.claimed.signalsApart
      tokensApart := by simpa only [begins.tokens] using formed.claimed.tokensApart
      queuesApart := by simpa only [begins.signals, begins.tokens] using formed.claimed.queuesApart
      uncompleted := by simpa only [Queued, begins.signals, begins.tokens] using formed.claimed.uncompleted
      scopesIssued := fun other queued =>
        grows.issued (formed.claimed.scopesIssued other (by simpa only [Queued, begins.signals, begins.tokens] using queued))
      innerPlaced := fun other queued id named found member same => by
        have queuedBefore : Queued before other := by simpa only [Queued, begins.signals, begins.tokens] using queued
        rcases members found member with rfl | ⟨old, _⟩
        · exact absurd (same ▸ (List.mem_append_right _ named : id ∈ names other)) (unclaimed other queuedBefore)
        · exact formed.claimed.innerPlaced other queuedBefore id named found old same }
  case settled =>
    exact formed.settled.transport (.same begins.slots) issued grows
      (fun found inside unbegun => by
        rcases members found inside with rfl | ⟨old, _⟩
        · simp only [begins.isBegun, Bool.true_eq_false] at unbegun
        · exact .inl old)
      (fun _ queued => by simpa only [Queued, begins.signals, begins.tokens] using queued)
      (fun _ member => begins.signals ▸ member) (fun _ member => .inl (begins.scopes ▸ member))
  -- No open item waits on the begun occurrence: a reservation's item went before it began, a fresh one has none.
  case attachedReserved | typed | sited =>
    have waited : ∀ item ∈ itemList after.openItems, ∀ occurrence ∈ after.occurrences, occurrence.id = item.id.occurrence →
        occurrence.begun = true → occurrence ∈ before.occurrences := fun item member occurrence inside named _ => by
      rcases members occurrence inside with rfl | ⟨old, _⟩
      · exact absurd named.symm (itemsFree item (begins.items ▸ member)).1
      · exact old
    first
      | exact formed.attachedReserved.transport (fun _ member => begins.items ▸ member) waited
      | exact formed.typed.transport (fun _ member => begins.items ▸ member) waited fun _ member => begins.signals ▸ member
      | exact formed.sited.transport (fun _ member => begins.items ▸ member) fun item member occurrence inside named => by
          rcases members occurrence inside with rfl | ⟨old, _⟩
          · exact absurd named.symm (itemsFree item (begins.items ▸ member)).1
          · exact old
  case worked =>
    exact formed.worked.shrink (fun _ member => begins.items ▸ member) fun found inside unbegun => by
      rcases members found inside with rfl | ⟨old, _⟩
      · simp only [begins.isBegun, Bool.true_eq_false] at unbegun
      · exact old
  case roles =>
    refine formed.roles.transport fun found inside => ?_
    rcases members found inside with rfl | ⟨old, _⟩
    · rcases begins.source with ⟨reserved, reservation⟩ | ⟨reserved, rekeyed⟩ | fresh
      · exact .inr ⟨reserved, reservation.member, reservation.element.symm, reservation.role.symm⟩
      · exact .inr ⟨reserved, rekeyed.member, rekeyed.element.symm, rekeyed.role.symm⟩
      · exact .inl fun event => fresh.roled ▸ roled (fresh.element ▸ event)
    · exact .inr ⟨found, old, rfl, rfl⟩
  case bodyRoles =>
    refine formed.bodyRoles.transport fun found inside body => ?_
    rcases members found inside with rfl | ⟨old, _⟩
    · rcases begins.source with ⟨reserved, reservation⟩ | ⟨reserved, rekeyed⟩ | fresh
      · exact .inr ⟨reserved, reservation.member, reservation.element.symm, reservation.role.symm⟩
      · exact .inr ⟨reserved, rekeyed.member, rekeyed.element.symm, rekeyed.role.symm⟩
      · rw [fresh.element]
        exact .inl (bodied (fresh.roled.symm.trans body))
    · exact .inr ⟨found, old, rfl, rfl⟩
  -- No open item waits on the begun occurrence, as for `AttachedReserved`.
  case issuer => exact begins.issuer formed.issuer
  case busy => exact busy
  case busyCompact => exact busyCompact
  case holders => exact begins.slots ▸ formed.holders
  case registryCompact => exact begins.slots ▸ formed.registryCompact
  case retainedIn => exact begins.slots ▸ formed.retainedIn
  case resumes => exact begins.slots ▸ formed.resumes
  case called => exact formed.called.frame begins.calledIndex begins.scopeMap
  case triggers => exact begins.slots ▸ formed.triggers
  case parkedTargets => exact begins.slots ▸ formed.parkedTargets
  case parkedArrived =>
    -- a parked arrival's identity was issued and its record is begun, which no begun identity is (`unarmed`)
    intro waiting parked occurrence present named
    rw [begins.slots] at parked
    rcases members occurrence present with rfl | ⟨old, _⟩
    · have settled := formed.settled.parked waiting parked
      exact absurd named (unarmed _ settled.1 settled.2.1)
    · exact formed.parkedArrived waiting parked occurrence old named
  case parkedIndexed => exact (SlotsWithin.same begins.slots).indexed formed.parkedIndexed
  case rounds => exact formed.rounds.frame begins.offerRounds begins.transitions
  case indexes => exact formed.indexes.frame begins.index begins.calledIndex begins.offerRounds
  case reach => exact reach
  case tokensIn => exact by rw [TokensIndexed, begins.queued, begins.index]; exact formed.tokensIn
  case owners => exact by rw [OwnersIndexed, begins.ownersIndex, begins.scopeMap]; exact formed.owners
  case attached => exact by rw [AttachedIndexed, begins.attachedIndex, begins.itemMap.1]; exact formed.attached
  case elements => exact by rw [ElementsIndexed, begins.elementsIndex, begins.itemMap.1]; exact formed.elements
  case itemRoles =>
    intro item member found inside named
    rcases members found inside with rfl | ⟨old, _⟩
    · exact absurd named.symm (itemsFree item (begins.items ▸ member)).1
    · exact formed.itemRoles item (begins.items ▸ member) found old named
  case raises =>
    refine formed.raises.transport (fun _ _ queued => begins.signals ▸ queued) grows issued
      fun found inside unbegun => ?_
    rcases members found inside with rfl | ⟨old, _⟩
    · simp only [begins.isBegun, Bool.true_eq_false] at unbegun
    · exact old

end Kernel.Laws.State
