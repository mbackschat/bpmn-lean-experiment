import Kernel.Run
import Kernel.Laws.AdmissionRegistry
import Kernel.Laws.Step.Nested
import Kernel.Laws.Compensation
import Kernel.Proofs.Step

/-! # Spike (K5b reason C, fill (d)): the Compensation slot invariant a handler's `self` placement needs

Reason C places a compensation handler's work in a context of its own element when `handles program handler`. The
handler `Feature.Compensation.beginHandler` begins is a stored record's. This spike states the slot invariant that
supplies it, in two halves:

- `HandlersListed program c`: every record held in the slot, retained, pending or running, and every record it keeps
  (`Compensable.children`), names a handler its own subject's envelope lists. It holds of every program (no admission
  premise), since every writer either builds a record from its subject's envelope (`Compensation.placement`) or copies a
  subject and handler pair unchanged.
- `ListedHandle program`: every element a `compensationHandlers` list names `handles`; from admission
  (`listedHandle_of_admit`, the bridge from `compensation.handlerEventSubProcessStart`, `handlerNotForCompensation` and
  `handlerKind`).

Their composition (`handles_of_held`) is what fill (d) consumes. -/

namespace K5bCFills

open Kernel Kernel.Laws.State

/-! ## The invariant -/

/-- `handler`, if any, is listed by the envelope of `subject`'s element. -/
def ListedBy (program : Program) (subject : ElementId) (handler : Option ElementId) : Prop :=
  ∀ h, handler = some h → ∃ element ∈ program.elements, element.header.id = subject ∧
    ∃ envelope, element.envelope? = some envelope ∧ h ∈ envelope.compensationHandlers

/-- A record and every record it keeps name a handler their subject lists. -/
def RecordListed (program : Program) (record : Compensable) : Prop :=
  ListedBy program record.subject record.handler ∧
    ∀ child ∈ record.children.values, ListedBy program child.subject child.handler

/-- A record the slot holds: retained, or pending or running in a run. -/
def Holds (c : Compensations) (record : Compensable) : Prop :=
  (∃ k : Issue, c.retained[k]? = some record) ∨
    ∃ run ∈ c.runs, (∃ k : Issue, run.pending[k]? = some record) ∨
      ∃ x : ScopeOccurrenceId, run.running[x]? = some record

/-- **The slot invariant**: every record the slot holds is listed. -/
def HandlersListed (program : Program) (c : Compensations) : Prop :=
  ∀ record, Holds c record → RecordListed program record

/-- **The IL fact admission supplies**: every element a handler list names is a compensation handler by reason C's
reading. -/
def ListedHandle (program : Program) : Prop :=
  ∀ element ∈ program.elements, ∀ envelope, element.envelope? = some envelope →
    ∀ h ∈ envelope.compensationHandlers, handles program h = true

/-- What fill (d) consumes: a held record's handler `handles`. -/
theorem handles_of_held {program : Program} {c : Compensations} (listed : ListedHandle program)
    (held : HandlersListed program c) {record : Compensable} (holds : Holds c record) {h : ElementId}
    (named : record.handler = some h) : handles program h = true := by
  obtain ⟨element, member, -, envelope, enveloped, inside⟩ := (held record holds).1 h named
  exact listed element member envelope enveloped h inside

/-- The same for a record a held record keeps: what `begunChildren` hands back to a context. -/
theorem handles_of_kept {program : Program} {c : Compensations} (listed : ListedHandle program)
    (held : HandlersListed program c) {record : Compensable} (holds : Holds c record) {child : CompensableChild}
    (kept : child ∈ record.children.values) {h : ElementId} (named : child.handler = some h) :
    handles program h = true := by
  obtain ⟨element, member, -, envelope, enveloped, inside⟩ := (held record holds).2 child kept h named
  exact listed element member envelope enveloped h inside

/-! ## The bridge from admission -/

theorem associated_of_listed {program : Program} {element : Element} (member : element ∈ program.elements)
    {envelope : Envelope} (enveloped : element.envelope? = some envelope) {h : ElementId}
    (inside : h ∈ envelope.compensationHandlers) : AdmissionRegistry.associated program h = true := by
  unfold AdmissionRegistry.associated
  rw [List.any_eq_true]
  exact ⟨element, member, by simp [enveloped, inside]⟩

theorem trigger_compensation (start : Subscription) :
    Admission.Subscriptions.compensates start = start.trigger.isCompensation := by
  unfold Admission.Subscriptions.compensates Admission.Subscriptions.catchView Trigger.isCompensation triggerView
  cases start.trigger <;> rfl

/-- An Activity that passed its own check passed its handler placement's. -/
theorem placement_of_activity {program : Program} {throws : List Element} {header : Header} {payload : ActivityPayload}
    (passed : AdmissionRegistry.element program throws (.activity header payload) = none) :
    AdmissionRegistry.handlerPlacement program header payload.envelope none = none := by
  simp only [AdmissionRegistry.element, AdmissionRegistry.kindChecks, Option.orElse_eq_orElse, Option.orElse_eq_or,
    Option.or_eq_none_iff] at passed
  simp only [passed]

/-- A Scope that passed its own check passed its handler placement's. -/
theorem placement_of_scope {program : Program} {throws : List Element} {header : Header} {payload : ScopePayload}
    (passed : AdmissionRegistry.element program throws (.scope header payload) = none) :
    AdmissionRegistry.handlerPlacement program header payload.envelope
      ((Admission.Scopes.eventSubProcess? payload).map (·.1)) = none := by
  simp only [AdmissionRegistry.element, AdmissionRegistry.kindChecks, Option.orElse_eq_orElse, Option.orElse_eq_or,
    Option.or_eq_none_iff] at passed
  simp only [passed]

/-- **The bridge**: an admitted program lists only compensation handlers, by reason C's reading. -/
theorem listedHandle_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none) :
    ListedHandle program := by
  intro element member envelope enveloped h inside
  have refs := Laws.AdmissionRegistry.references_of_admit admitted
  unfold Admission.Flow.references at refs
  dsimp only at refs
  split at refs
  · rename_i passed
    simp only [Bool.and_eq_true, List.all_eq_true] at passed
    have resolves := passed.1.2 element member
    unfold Admission.Flow.handlerResolves at resolves
    rw [List.all_eq_true] at resolves
    have found := resolves h (by simp [enveloped, inside])
    obtain ⟨target, located⟩ := Option.isSome_iff_exists.mp found
    have targetMember := Laws.IL.element?_mem located
    have named := Laws.IL.element?_header located
    have associated := associated_of_listed member enveloped inside
    have own := Laws.AdmissionRegistry.element_of_admit admitted targetMember
    unfold handles
    rw [located, Option.any_some]
    cases target with
    | activity header payload =>
      have header_id : header.id = h := named
      have placed := placement_of_activity own
      simp only [AdmissionRegistry.handlerPlacement, header_id, associated, Bool.true_and] at placed
      split at placed
      · cases placed
      · rename_i marked
        simp only [Bool.not_eq_true', Bool.not_eq_false] at marked
        simp [Element.isCompensationActivity, Element.envelope?, marked]
    | scope header payload =>
      have header_id : header.id = h := named
      have placed := placement_of_scope own
      unfold AdmissionRegistry.handlerPlacement at placed
      cases esp : Admission.Scopes.eventSubProcess? payload with
      | some pair =>
        obtain ⟨start, interrupting⟩ := pair
        simp only [esp, Option.map_some, header_id, associated, Bool.true_and] at placed
        split at placed
        · cases placed
        · rename_i compensating
          have kind : payload.kind = .eventSubProcess start interrupting := by
            unfold Admission.Scopes.eventSubProcess? at esp
            split at esp <;> simp_all
          simp only [Bool.not_eq_true', Bool.not_eq_false] at compensating
          simp [Element.scope?, kind, ScopeKind.start?, ← trigger_compensation, compensating]
      | none =>
        simp only [esp, Option.map_none, header_id, associated, Bool.true_and] at placed
        split at placed
        · cases placed
        · rename_i marked
          simp only [Bool.not_eq_true', Bool.not_eq_false] at marked
          simp [Element.isCompensationActivity, Element.envelope?, marked]
    | event header payload =>
      simp only [AdmissionRegistry.element, AdmissionRegistry.handlerKind, Option.orElse_eq_orElse,
        Option.orElse_eq_or, Option.or_eq_none_iff, Element.activity?, Element.scope?, Element.header,
        Option.isNone_none, Bool.true_and] at own
      rw [show header.id = h from named, associated] at own
      simp at own
    | gateway header payload =>
      simp only [AdmissionRegistry.element, AdmissionRegistry.handlerKind, Option.orElse_eq_orElse,
        Option.orElse_eq_or, Option.or_eq_none_iff, Element.activity?, Element.scope?, Element.header,
        Option.isNone_none, Bool.true_and] at own
      rw [show header.id = h from named, associated] at own
      simp at own
    | start header payload =>
      simp only [AdmissionRegistry.element, AdmissionRegistry.handlerKind, Option.orElse_eq_orElse,
        Option.orElse_eq_or, Option.or_eq_none_iff, Element.activity?, Element.scope?, Element.header,
        Option.isNone_none, Bool.true_and] at own
      rw [show header.id = h from named, associated] at own
      simp at own
  · cases refs

#print axioms listedHandle_of_admit

/-! ## Writers: the slot's primitives

Every executable write of a record field, found by reading every write site of `Compensations.retained` and
`runMap` outside the laws (not by probe hits): `State.retain`, `storeRun`, `startRun`, `eraseRun`, `unholdRun`,
`dropRuns` (`Kernel/State/Summarized.lean`), `FeatureSlots.clear` (`Kernel/State/Slots.lean`, read by
`State.clearInside`), `State.leaveScope`'s `dropRetainedIn` (`Kernel/State/Removal.lean`), and the commit's
`renameSlots`/`renameSlotsAt` (`Kernel/State/Rename.lean`); `Step.compact`'s own slot write touches the marks alone
(`Kernel/Step/Commit.lean`). -/

theorem HandlersListed.sub {program : Program} {c d : Compensations} (held : HandlersListed program c)
    (sub : ∀ record, Holds d record → Holds c record) : HandlersListed program d :=
  fun record holds => held record (sub record holds)

/-- A compensation whose retained records are `retained` and whose runs are `c`'s. -/
theorem holds_retained {c d : Compensations} (runs : d.runMap = c.runMap) {record : Compensable}
    (holds : Holds d record) : (∃ k : Issue, d.retained[k]? = some record) ∨ Holds c record := by
  rcases holds with retained | ⟨run, member, inner⟩
  · exact .inl retained
  · exact .inr (.inr ⟨run, by rw [runs_eq, ← runs]; exact member, inner⟩)

theorem listed_retainedBy {program : Program} {c d : Compensations} (held : HandlersListed program c)
    (runs : d.runMap = c.runMap) (retained : ∀ (k : Issue) record, d.retained[k]? = some record →
      RecordListed program record) : HandlersListed program d := fun record holds =>
  (holds_retained runs holds).elim (fun ⟨k, found⟩ => retained k record found) (held record)

/-- `State.retain`: the records taken go, the added ones come. -/
theorem listed_retain {program : Program} {s : State} (held : HandlersListed program s.slots.compensation)
    (taken : List Issue) {added : List Compensable} (listed : ∀ record ∈ added, RecordListed program record) :
    HandlersListed program (s.retain taken added).slots.compensation := by
  rw [retain_eq]
  refine listed_retainedBy held rfl fun k record found => ?_
  rcases adding_getElem?_cases found with old | ⟨entry, inside, -, same⟩
  · rw [without_getElem?] at old
    split at old
    · cases old
    · exact held record (.inl ⟨k, old⟩)
  · exact same ▸ listed entry inside

/-- `Compensations.putRun`, the stored run's records listed. -/
theorem listed_putRun {program : Program} {c : Compensations} (held : HandlersListed program c) {run : CompensationRun}
    (pending : ∀ (k : Issue) record, run.pending[k]? = some record → RecordListed program record)
    (running : ∀ (x : ScopeOccurrenceId) record, run.running[x]? = some record → RecordListed program record) :
    HandlersListed program (c.putRun run) := by
  intro record holds
  rcases holds with ⟨k, found⟩ | ⟨other, member, inner⟩
  · exact held record (.inl ⟨k, by rwa [putRun_retained] at found⟩)
  · rw [putRun_runs] at member
    rcases mem_put_or member with old | rfl
    · exact held record (.inr ⟨other, old, inner⟩)
    · rcases inner with ⟨k, found⟩ | ⟨x, found⟩
      · exact pending k record found
      · exact running x record found

theorem listed_removeRun {program : Program} {c : Compensations} (held : HandlersListed program c) (key : RunKey) :
    HandlersListed program (c.removeRun key) := by
  intro record holds
  rcases holds with ⟨k, found⟩ | ⟨other, member, inner⟩
  · exact held record (.inl ⟨k, by rwa [removeRun_retained] at found⟩)
  · rw [runs_eq, removeRun_runMap, mem_runList_erase] at member
    exact held record (.inr ⟨other, member.1, inner⟩)

theorem listed_unholdContext {program : Program} {c : Compensations} (held : HandlersListed program c) (key : RunKey)
    (context : ScopeOccurrenceId) : HandlersListed program (c.unholdContext key context) := by
  intro record holds
  rcases holds with ⟨k, found⟩ | ⟨other, member, inner⟩
  · exact held record (.inl ⟨k, by rwa [unholdContext_retained] at found⟩)
  · rw [runs_eq, unholdContext_runMap, runList_unhold] at member
    obtain ⟨old, was, rfl⟩ := List.mem_map.mp member
    refine held record (.inr ⟨old, was, ?_⟩)
    split at inner
    · rcases inner with pending | ⟨x, found⟩
      · exact .inl pending
      · rw [Std.ExtTreeMap.getElem?_erase] at found
        split at found
        · cases found
        · exact .inr ⟨x, found⟩
    · exact inner

theorem listed_dropScopes {program : Program} {c : Compensations} (held : HandlersListed program c)
    (inside : List ScopeOccurrenceId) : HandlersListed program (c.dropScopes inside) :=
  dropScopes_induct (HandlersListed program) (fun _ key held => listed_removeRun held key) inside c held

theorem foldl_erase_getElem? {α : Type} (keys : List Issue) (records : Records α) (k : Issue) {value : α}
    (found : (keys.foldl (·.erase ·) records)[k]? = some value) : records[k]? = some value := by
  induction keys generalizing records with
  | nil => exact found
  | cons head rest ih =>
    have before := ih _ found
    rw [Std.ExtTreeMap.getElem?_erase] at before
    split at before
    · cases before
    · exact before

theorem listed_dropRetainedIn {program : Program} {c : Compensations} (held : HandlersListed program c)
    (scopes : List ScopeOccurrenceId) : HandlersListed program (c.dropRetainedIn scopes) := by
  rw [dropRetainedIn_eq]
  exact listed_retainedBy held rfl fun k record found => held record (.inl ⟨k, foldl_erase_getElem? _ _ _ found⟩)

/-! ### The state operations over them -/

theorem listed_storeRun {program : Program} {s : State} (held : HandlersListed program s.slots.compensation)
    {run : CompensationRun}
    (pending : ∀ (k : Issue) record, run.pending[k]? = some record → RecordListed program record)
    (running : ∀ (x : ScopeOccurrenceId) record, run.running[x]? = some record → RecordListed program record) :
    HandlersListed program (s.storeRun run).slots.compensation := by
  rw [storeRun_eq]; exact listed_putRun held pending running

theorem listed_startRun {program : Program} {s : State} (held : HandlersListed program s.slots.compensation)
    {run : CompensationRun}
    (pending : ∀ (k : Issue) record, run.pending[k]? = some record → RecordListed program record)
    (running : ∀ (x : ScopeOccurrenceId) record, run.running[x]? = some record → RecordListed program record) :
    HandlersListed program (s.startRun run).slots.compensation := by
  rw [startRun_eq]
  have put := listed_putRun held pending running
  refine listed_retainedBy put (by rfl) fun k record found => ?_
  rw [without_getElem?] at found
  split at found
  · cases found
  · exact held record (.inl ⟨k, found⟩)

theorem listed_eraseRun {program : Program} {s : State} (held : HandlersListed program s.slots.compensation)
    (key : RunKey) : HandlersListed program (s.eraseRun key).slots.compensation := by
  rw [eraseRun_eq]; exact listed_removeRun held key

theorem listed_unholdRun {program : Program} {s : State} (held : HandlersListed program s.slots.compensation)
    (key : RunKey) (context : ScopeOccurrenceId) : HandlersListed program (s.unholdRun key context).slots.compensation := by
  rw [unholdRun_eq]; exact listed_unholdContext held key context

theorem listed_dropRuns {program : Program} {s : State} (held : HandlersListed program s.slots.compensation)
    (inside : List ScopeOccurrenceId) : HandlersListed program (s.dropRuns inside).slots.compensation := by
  rw [dropRuns_eq]; exact listed_dropScopes held inside

theorem listed_clearInside {program : Program} {le : Issue → Issue → Bool} {s : State}
    (held : HandlersListed program s.slots.compensation) (scope : ScopeOccurrenceId) (keep : List OccurrenceId) :
    HandlersListed program (s.clearInside le scope keep).slots.compensation := by
  obtain ⟨_, made⟩ := clearInside_eq (le := le) s scope keep
  rw [made]
  have dropped := listed_dropScopes held (s.subtree le scope)
  refine listed_retainedBy dropped rfl fun k record found => ?_
  have retained := listed_dropRetainedIn held ((s.subtree le scope).filter (· != scope))
  exact retained record (.inl ⟨k, found⟩)

theorem listed_leaveScope {program : Program} {le : Issue → Issue → Bool} {s : State}
    (held : HandlersListed program s.slots.compensation) (scope : ScopeOccurrenceId) :
    HandlersListed program (s.leaveScope le scope).slots.compensation := by
  rw [leaveScope_slots_eq]
  exact listed_dropRetainedIn (listed_clearInside held scope []) [scope]

#print axioms listed_leaveScope
#print axioms listed_startRun

/-! ## Writers: the records the Compensation hooks build -/

theorem foldl_insert_getElem? {κ ν β : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] (key : β → κ)
    (value : β → ν) : ∀ (l : List β) (m : TreeMap κ ν compare) (k : κ) (v : ν),
      (l.foldl (fun m e => m.insert (key e) (value e)) m)[k]? = some v → m[k]? = some v ∨ ∃ e ∈ l, value e = v
  | [], _, _, _, found => .inl found
  | head :: rest, m, k, v, found => by
    rcases foldl_insert_getElem? key value rest _ k v found with old | ⟨e, inside, same⟩
    · rw [Std.ExtTreeMap.getElem?_insert] at old
      split at old
      · exact .inr ⟨head, List.mem_cons_self, Option.some.inj old⟩
      · exact .inl old
    · exact .inr ⟨e, List.mem_cons_of_mem _ inside, same⟩

theorem mem_childRecords {children : List CompensableChild} {child : CompensableChild}
    (member : child ∈ (Feature.Compensation.childRecords children).values) : child ∈ children := by
  obtain ⟨k, found⟩ := Keyed.mem_values_iff.mp member
  unfold Feature.Compensation.childRecords at found
  rcases foldl_insert_getElem? (fun c : CompensableChild => c.completion) (fun c => c) children ∅ k child found with
    empty | ⟨e, inside, same⟩
  · simp at empty
  · exact same ▸ inside

theorem recordsOf_getElem? {records : List Compensable} {k : Issue} {record : Compensable}
    (found : (Feature.Compensation.recordsOf records)[k]? = some record) : record ∈ records := by
  unfold Feature.Compensation.recordsOf at found
  rcases foldl_insert_getElem? (fun c : Compensable => c.completion) (fun c => c) records ∅ k record found with
    empty | ⟨e, inside, same⟩
  · simp at empty
  · exact same ▸ inside

/-- What a kept or begun record names: one subject and handler pair it was built from. -/
def SameNames (child : CompensableChild) (subject : ElementId) (handler : Option ElementId) : Prop :=
  child.subject = subject ∧ child.handler = handler

theorem listedBy_of_names {program : Program} {subject : ElementId} {handler : Option ElementId}
    {subject' : ElementId} {handler' : Option ElementId} (listed : ListedBy program subject handler)
    (same : subject' = subject) (sameHandler : handler' = handler) : ListedBy program subject' handler' := by
  subst same sameHandler; exact listed

/-- `keptRecords`: the record itself and its children, regrouped, keep their names. -/
theorem listed_keptRecords {program : Program} {record : Compensable} (listed : RecordListed program record) :
    ∀ child ∈ Feature.Compensation.keptRecords record, ListedBy program child.subject child.handler := by
  intro child member
  simp only [Feature.Compensation.keptRecords, List.mem_cons, List.mem_map] at member
  rcases member with rfl | ⟨old, inside, rfl⟩
  · exact listed.1
  · exact listed.2 old inside

/-- `releaseKept`: each begun record is a direct one's names, holding below ones' names. -/
theorem releaseKept_names (context : ScopeOccurrenceId) : ∀ (direct below : List CompensableChild) (record : Compensable),
    record ∈ Feature.Compensation.releaseKept context direct below →
      (∃ child ∈ direct, record.subject = child.subject ∧ record.handler = child.handler) ∧
      ∀ kept ∈ record.children.values, ∃ child ∈ below, kept.subject = child.subject ∧ kept.handler = child.handler
  | [], _, _, member => by simp [Feature.Compensation.releaseKept] at member
  | child :: direct, below, record, member => by
    simp only [Feature.Compensation.releaseKept, List.mem_cons] at member
    rcases member with rfl | later
    · refine ⟨⟨child, List.mem_cons_self, rfl, rfl⟩, fun kept inside => ?_⟩
      have from_ := mem_childRecords inside
      obtain ⟨old, oldIn, rfl⟩ := List.mem_map.mp from_
      have kept : old ∈ below := by
        simp only [List.partition_eq_filter_filter, List.mem_filter] at oldIn; exact oldIn.1
      exact ⟨old, kept, rfl, rfl⟩
    · obtain ⟨⟨found, foundIn, subject, handler⟩, children⟩ := releaseKept_names context direct _ record later
      refine ⟨⟨found, List.mem_cons_of_mem _ foundIn, subject, handler⟩, fun kept inside => ?_⟩
      obtain ⟨old, oldIn, same⟩ := children kept inside
      have rest : old ∈ below := by
        simp only [List.partition_eq_filter_filter, List.mem_filter] at oldIn; exact oldIn.1
      exact ⟨old, rest, same⟩

/-- `begunChildren`: the records a begun record hands its context are listed when it is. -/
theorem listed_begunChildren {program : Program} {record : Compensable} (listed : RecordListed program record)
    (context : ScopeOccurrenceId) :
    ∀ begun ∈ Feature.Compensation.begunChildren record context, RecordListed program begun := by
  intro begun member
  unfold Feature.Compensation.begunChildren at member
  obtain ⟨⟨child, childIn, subject, handler⟩, children⟩ := releaseKept_names context _ _ begun member
  have side : ∀ x ∈ (record.children.values.partition (·.group.isEmpty)).1, x ∈ record.children.values := fun x inside => by
    simp only [List.partition_eq_filter_filter] at inside; exact (List.mem_filter.mp inside).1
  have side2 : ∀ x ∈ (record.children.values.partition (·.group.isEmpty)).2, x ∈ record.children.values := fun x inside => by
    simp only [List.partition_eq_filter_filter] at inside; exact (List.mem_filter.mp inside).1
  refine ⟨listedBy_of_names (listed.2 child (side child childIn)) subject handler, fun kept inside => ?_⟩
  obtain ⟨old, oldIn, same, sameHandler⟩ := children kept inside
  exact listedBy_of_names (listed.2 old (side2 old oldIn)) same sameHandler

theorem mem_retainedWithin {c : Compensations} {scopes : List ScopeOccurrenceId} {record : Compensable}
    (member : record ∈ c.retainedWithin scopes) : ∃ k : Issue, c.retained[k]? = some record := by
  unfold Compensations.retainedWithin at member
  obtain ⟨k, -, found⟩ := List.mem_filterMap.mp member
  cases held : c.retained[k]? with
  | none => simp [held] at found
  | some r =>
    simp only [held, Option.filter_some] at found
    split at found
    · exact ⟨k, held.trans found⟩
    · cases found

theorem issuePosition_slots (state : State) : state.issuePosition.1.slots = state.slots := by
  simp only [State.issuePosition, State.issue]

/-- **`Hooks.completed`**: a completion's record names a handler its subject lists (`placement_from`), and keeps
records the slot held. -/
theorem listed_completed {ctx : Ctx} {occurrence : Occurrence} {state after : State}
    (held : HandlersListed ctx.program state.slots.compensation)
    (ran : Feature.Compensation.completed ctx occurrence state = .ok after) :
    HandlersListed ctx.program after.slots.compensation := by
  unfold Feature.Compensation.completed at ran
  split at ran
  · cases ran; exact held
  · rename_i handler target placed
    dsimp only at ran
    have innerHeld : ∀ record ∈ (((Feature.Compensation.ownedScope? ctx occurrence state).map fun scope =>
        state.slots.compensation.retainedWithin [scope.id]).getD []).mergeSort (Feature.Compensation.retainedBefore ctx),
        RecordListed ctx.program record := fun record member => by
      rw [List.mem_mergeSort] at member
      cases owned : Feature.Compensation.ownedScope? ctx occurrence state with
      | none => simp [owned] at member
      | some scope =>
        simp only [owned, Option.map_some, Option.getD_some] at member
        exact held record (.inl (mem_retainedWithin member))
    split at ran
    · cases ran; exact held
    · split at ran
      · cases ran
        refine listed_retain held _ fun record member => ?_
        obtain ⟨old, oldIn, rfl⟩ := List.mem_map.mp member
        exact innerHeld old oldIn
      · rcases issued : state.issuePosition with ⟨issuedState, completion⟩
        simp only [issued] at ran
        cases ran
        have slots : issuedState.slots = state.slots := by
          have := issuePosition_slots state; rw [issued] at this; exact this
        refine listed_retain (by rw [slots]; exact held) _ fun record member => ?_
        simp only [List.mem_singleton] at member
        subst member
        refine ⟨fun h named => ?_, fun child inside => ?_⟩
        · obtain ⟨element, envelope, found, enveloped, listed⟩ := (Laws.Compensation.placement_from placed).2 h named
          exact ⟨element, Laws.IL.element?_mem found, Laws.IL.element?_header found, envelope, enveloped, listed⟩
        · obtain ⟨record, recordIn, kept⟩ := List.mem_flatMap.mp (mem_childRecords inside)
          exact listed_keptRecords (innerHeld record recordIn) child kept

#print axioms listed_completed
#print axioms listed_begunChildren

/-! ## The runs: `beginHandler`, `advance` and `release`, by fuel -/

theorem listed_slots {program : Program} {s t : State} (held : HandlersListed program s.slots.compensation)
    (same : t.slots = s.slots) : HandlersListed program t.slots.compensation := by rw [same]; exact held

theorem enterScope_slots (state : State) (element : ElementId) (parent : ScopeOccurrenceId)
    (locals : List (String × Value)) : (state.enterScope element parent locals none).1.slots = state.slots := by
  rw [enterScope_eq]

theorem openHandlerJob_slots (state : State) (dueMs : Nat) (priority : Option Int) (element : ElementId)
    (context : ScopeOccurrenceId) : (state.openHandlerJob dueMs priority element context).1.slots = state.slots := by
  simp only [State.openHandlerJob, State.openSubscription, State.reserve, State.issueOccurrence, State.activate,
    State.issuePosition, State.issueItem, State.issue, State.putItem]

theorem foldl_signal_slots (state : State) (signals : List Issue) (f : Issue → Signal) :
    (signals.foldl (fun current completion => current.signal (f completion)) state).slots = state.slots := by
  induction signals generalizing state with
  | nil => rfl
  | cons head rest ih => exact ih _

def AdvanceListed (ctx : Ctx) (fuel : Nat) : Prop :=
  ∀ scope trigger state after, HandlersListed ctx.program state.slots.compensation →
    Feature.Compensation.advance ctx scope trigger state fuel = .ok after → HandlersListed ctx.program after.slots.compensation

def ReleaseListed (ctx : Ctx) (fuel : Nat) : Prop :=
  ∀ context owner state after, HandlersListed ctx.program state.slots.compensation →
    Feature.Compensation.release ctx context owner state fuel = .ok after →
      HandlersListed ctx.program after.slots.compensation

def BeginListed (ctx : Ctx) (fuel : Nat) : Prop :=
  ∀ trigger scope state record after context, HandlersListed ctx.program state.slots.compensation →
    RecordListed ctx.program record →
    Feature.Compensation.beginHandler ctx trigger scope state record fuel = .ok (after, context) →
      HandlersListed ctx.program after.slots.compensation

theorem beginsEach_listed {ctx : Ctx} {begin : State → Compensable → Except Failure (State × ScopeOccurrenceId)}
    (keeps : ∀ state record after context, HandlersListed ctx.program state.slots.compensation →
      RecordListed ctx.program record → begin state record = .ok (after, context) →
        HandlersListed ctx.program after.slots.compensation)
    {state : State} {started : List (ScopeOccurrenceId × Compensable)} {final : State}
    (each : Laws.Compensation.BeginsEach begin state started final) (listed : ∀ e ∈ started, RecordListed ctx.program e.2)
    (held : HandlersListed ctx.program state.slots.compensation) : HandlersListed ctx.program final.slots.compensation := by
  induction each with
  | nil => exact held
  | cons ran _ ih =>
    exact ih (fun e inside => listed e (List.mem_cons_of_mem _ inside))
      (keeps _ _ _ _ held (listed _ List.mem_cons_self) ran)

theorem pending_listed {program : Program} {c : Compensations} (held : HandlersListed program c)
    {run : CompensationRun} (member : run ∈ c.runs) {record : Compensable} (inside : record ∈ run.pending.values) :
    RecordListed program record := by
  obtain ⟨k, found⟩ := Keyed.mem_values_iff.mp inside
  exact held record (.inr ⟨run, member, .inl ⟨k, found⟩⟩)

theorem runs_listed {ctx : Ctx} : ∀ fuel, AdvanceListed ctx fuel ∧ ReleaseListed ctx fuel ∧ BeginListed ctx fuel
  | 0 => ⟨fun _ _ _ _ _ ran => by simp only [ExceptT.stM_eq, Feature.Compensation.advance, reduceCtorEq] at ran,
    fun _ _ _ _ _ ran => by simp only [ExceptT.stM_eq, Feature.Compensation.release, reduceCtorEq] at ran,
    fun _ _ _ _ _ _ _ _ ran => by simp only [Feature.Compensation.beginHandler, reduceCtorEq] at ran⟩
  | fuel + 1 => by
    obtain ⟨advances, releases, begins⟩ := runs_listed (ctx := ctx) fuel
    refine ⟨?_, ?_, ?_⟩
    · intro scope trigger state after held ran
      obtain ⟨less, run, more, first, ended | progress⟩ := Laws.Compensation.advance_spec ran
      · cases more
        obtain ⟨-, -, dropped, finished, rfl, rfl, none_, complete, occur, group, raise⟩ := ended
        have erased := listed_eraseRun held { scope, trigger }
        have endedListed : HandlersListed ctx.program
            (run.leave.elim (state.eraseRun { scope, trigger })
              (fun occurrence => (state.eraseRun { scope, trigger }).signal (.cancel occurrence))).slots.compensation := by
          cases run.leave <;> exact erased
        rcases onEnd : run.onEnd with resume | _
        · rcases resume with _ | resume
          · rw [none_ onEnd]; exact endedListed
          · rcases resume with ⟨occurrence, leave⟩ | ⟨element, at_, leave⟩ | ⟨code, message, decided⟩
            · rw [complete occurrence leave onEnd]; exact endedListed
            · rw [occur element at_ leave onEnd]; exact endedListed
            · obtain ⟨owner, -, rfl⟩ := raise code message decided onEnd; exact endedListed
        · obtain ⟨owner, -, released⟩ := group onEnd
          exact releases _ _ _ _ endedListed released
      · cases more
        obtain ⟨started, begun, -, perm, -, -, each, rfl⟩ := progress
        have member := first.mem
        have startedListed : ∀ e ∈ started, RecordListed ctx.program e.2 := fun e inside => by
          have mapped : e.2 ∈ started.map (·.2) := List.mem_map_of_mem inside
          rw [perm.mem_iff, List.mem_filter] at mapped
          exact pending_listed held member mapped.1
        have begunListed := beginsEach_listed (fun _ _ _ _ held listed ran => begins _ _ _ _ _ _ held listed ran)
          each startedListed held
        rw [show ∀ t : State, (List.foldl (fun current completion => current.signal
            (Feature.Compensation.joinReady (Feature.Compensation.marked ctx run) completion))
            t (Feature.Compensation.newlyReady ctx run)).slots = t.slots from fun t =>
          foldl_signal_slots t _ _]
        refine listed_storeRun begunListed (fun k record found => ?_) (fun x record found => ?_)
        · simp only [Std.ExtTreeMap.getElem?_filter'] at found
          cases pend : (Feature.Compensation.marked ctx run).pending[k]? with
          | none => simp [pend] at found
          | some r =>
            simp only [pend, Option.filter_some] at found
            split at found
            · cases found
              exact held _ (.inr ⟨run, member, .inl ⟨k, pend⟩⟩)
            · cases found
        · rcases foldl_insert_getElem? (fun e : ScopeOccurrenceId × Compensable => e.1) (fun e => e.2) started _ x record
              found with old | ⟨e, inside, rfl⟩
          · exact held _ (.inr ⟨run, member, .inr ⟨x, old⟩⟩)
          · exact startedListed e inside
    · intro context owner state after held ran
      simp only [Feature.Compensation.release] at ran
      split at ran
      · cases ran
        exact listed_leaveScope held context
      · exact advances _ _ _ _ (listed_unholdRun (listed_leaveScope held context) owner.key context) ran
    · intro trigger scope state record after context held listed ran
      obtain ⟨less, entered, began, facts, more, rfl, group | handled⟩ := Laws.Compensation.beginHandler_spec ran
      · cases more
        obtain ⟨-, entering, nested⟩ := group
        have enteredHeld : HandlersListed ctx.program entered.slots.compensation := by
          have := enterScope_slots state record.subject scope record.snapshot.toList
          rw [entering] at this
          exact listed_slots held this
        refine listed_slots (s := began) ?_ (by rw [recordWrites_eq])
        refine advances _ _ _ _ (listed_storeRun enteredHeld ?pend ?run) nested
        case run =>
          intro x r found
          simp at found
        case pend =>
          intro k r found
          have inside := recordsOf_getElem? found
          rw [List.mem_mergeSort] at inside
          exact listed_begunChildren listed context r inside
      · cases more
        obtain ⟨handler, element, priority, -, -, -, entering, rfl⟩ := handled
        have enteredHeld : HandlersListed ctx.program entered.slots.compensation := by
          have := enterScope_slots state handler scope record.snapshot.toList
          rw [entering] at this
          exact listed_slots held this
        have retained := listed_retain enteredHeld [] (listed_begunChildren listed context)
        have job := openHandlerJob_slots (entered.retain [] (Feature.Compensation.begunChildren record context))
          (entered.retain [] (Feature.Compensation.begunChildren record context)).logicalTimeMs priority handler context
        rw [recordWrites_eq]
        by_cases stands : ctx.program.standsHandler handler = true
        · simp only [stands, ↓reduceIte]
          exact listed_slots retained job
        · simp only [stands, Bool.false_eq_true, ↓reduceIte]
          exact retained

/-- **`Signal.compensate`**: a run takes records the slot retained. -/
theorem listed_compensate {ctx : Ctx} {scope : ScopeOccurrenceId} {activity : Option ElementId}
    {trigger : OccurrenceName} {leave : Option OccurrenceId} {resume : Option Resume} {state after : State}
    (held : HandlersListed ctx.program state.slots.compensation)
    (ran : Feature.Compensation.compensate ctx scope activity trigger leave resume state = .ok after) :
    HandlersListed ctx.program after.slots.compensation := by
  unfold Feature.Compensation.compensate at ran
  refine (runs_listed _).1 _ _ _ _ (listed_startRun held (fun k record found => ?_) (fun x r found => by
    change (∅ : TreeMap ScopeOccurrenceId Compensable compare)[x]? = some r at found
    simp at found)) ran
  have inside := recordsOf_getElem? found
  rw [List.mem_mergeSort, List.mem_filter] at inside
  exact held record (.inl (mem_retainedWithin inside.1))

/-- **`Hooks.handlerCompleted`** and **`handlerEnded`**: the run holding the context releases it. -/
theorem listed_handlerCompleted {ctx : Ctx} {occurrence : Occurrence} {state after : State}
    (held : HandlersListed ctx.program state.slots.compensation)
    (ran : Feature.Compensation.handlerCompleted ctx occurrence state = .ok after) :
    HandlersListed ctx.program after.slots.compensation := by
  unfold Feature.Compensation.handlerCompleted at ran
  split at ran
  · cases ran
  · split at ran
    · cases ran
    · exact (runs_listed _).2.1 _ _ _ _ held ran

theorem listed_handlerEnded {ctx : Ctx} {occurrence : Occurrence} {state after : State}
    (held : HandlersListed ctx.program state.slots.compensation)
    (ran : Feature.Compensation.handlerEnded ctx occurrence state = .ok after) :
    HandlersListed ctx.program after.slots.compensation := by
  unfold Feature.Compensation.handlerEnded at ran
  split at ran
  · exact listed_handlerCompleted held ran
  · cases ran; exact held

theorem listed_dropWithin {ctx : Ctx} {scope : ScopeOccurrenceId} {state : State}
    (held : HandlersListed ctx.program state.slots.compensation) :
    HandlersListed ctx.program (Feature.Compensation.dropWithin ctx scope state).slots.compensation :=
  listed_dropRuns held _

/-- **`Signal.compensationReady`**: a readied join begins a record its run held pending. -/
theorem listed_ready {ctx : Ctx} {scope : ScopeOccurrenceId} {trigger : OccurrenceName} {ordinal : Nat}
    {state after : State} (held : HandlersListed ctx.program state.slots.compensation)
    (ran : Feature.Compensation.ready ctx scope trigger ordinal state = .ok after) :
    HandlersListed ctx.program after.slots.compensation := by
  unfold Feature.Compensation.ready at ran
  split at ran
  · cases ran
  · rename_i owner found
    have member : owner ∈ state.slots.compensation.runs := by
      cases stored : state.slots.compensation.runMap[({ scope, trigger } : RunKey)]? with
      | none => simp [stored] at found
      | some record =>
        simp only [stored, Option.map_some, Option.some.injEq] at found
        subst found
        rw [runs_eq, mem_runList]
        simpa [RunRecord.toRun, CompensationRun.key, CompensationRun.toRecord] using stored
    split at ran
    · rename_i completion _
      split at ran
      · cases ran
      · rename_i record pend
        split at ran
        · cases ran
        · split at ran
          · cases ran
          · simp only [bind, Except.bind] at ran
            split at ran
            · cases ran
            · rename_i result begun
              cases ran
              have recordListed : RecordListed ctx.program record := held record (.inr ⟨owner, member, .inl ⟨_, pend⟩⟩)
              have begunListed := (runs_listed _).2.2 _ _ _ _ _ _ held recordListed begun
              refine listed_storeRun begunListed (fun k r found => ?_) (fun x r found => ?_)
              · rw [Std.ExtTreeMap.getElem?_erase] at found
                split at found
                · cases found
                · exact held r (.inr ⟨owner, member, .inl ⟨k, found⟩⟩)
              · rw [Std.ExtTreeMap.getElem?_insert] at found
                split at found
                · cases found; exact recordListed
                · exact held r (.inr ⟨owner, member, .inr ⟨x, found⟩⟩)
    · split at ran
      · exact (runs_listed _).1 _ _ _ _ (listed_unholdRun held _ _) ran
      · cases ran

#print axioms runs_listed
#print axioms listed_compensate
#print axioms listed_ready

end K5bCFills
