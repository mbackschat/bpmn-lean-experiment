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

/-! ## The commit's renaming (`renameSlots`, under both `renameState` and `renameSlotsAt`) -/

theorem mem_touchedFound {κ ν : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] {moves : κ → Bool} {bound : Nat}
    {touched : Unit → List κ} {m : TreeMap κ ν compare} {e : κ × ν} (member : e ∈ touchedFound moves bound touched m) :
    m[e.1]? = some e.2 := by
  rw [Keyed.touchedFound_def] at member
  split at member
  · exact Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_filter.mp member).1
  · exact (Keyed.mem_foundEntries.mp member).2

/-- A record renamed keeps its subject, handler and every kept record's names. -/
theorem listed_renameCompensable {program : Program} (r : Issue → Issue) {record : Compensable}
    (listed : RecordListed program record) : RecordListed program (renameCompensable r record) := by
  rw [renameCompensable_eq]
  refine ⟨listed.1, fun child inside => ?_⟩
  obtain ⟨k, found⟩ := Keyed.mem_values_iff.mp inside
  obtain ⟨old, kept, was, -, rfl⟩ := renameRecords_of found
  rw [renameChild_eq]
  exact listed.2 kept (Keyed.mem_values_iff.mpr ⟨old, was⟩)

theorem listed_foldl_putRun {program : Program} (runs : List CompensationRun)
    (each : ∀ run ∈ runs, (∀ (k : Issue) record, run.pending[k]? = some record → RecordListed program record) ∧
      ∀ (x : ScopeOccurrenceId) record, run.running[x]? = some record → RecordListed program record) :
    ∀ c, HandlersListed program c → HandlersListed program (runs.foldl Compensations.putRun c) := by
  induction runs with
  | nil => exact fun _ held => held
  | cons run rest ih =>
    intro c held
    exact ih (fun other inside => each other (List.mem_cons_of_mem _ inside)) _
      (listed_putRun held (each run List.mem_cons_self).1 (each run List.mem_cons_self).2)

theorem listed_foldl_removeRun {program : Program} (runs : List CompensationRun) :
    ∀ c, HandlersListed program c → HandlersListed program (runs.foldl (fun kept run => kept.removeRun run.key) c) := by
  induction runs with
  | nil => exact fun _ held => held
  | cons run rest ih => exact fun c held => ih _ (listed_removeRun held run.key)

/-- A run renamed holds its records renamed. -/
theorem listed_renameRun {program : Program} (r : Issue → Issue) {c : Compensations} (held : HandlersListed program c)
    {run : CompensationRun} (member : run ∈ c.runs) :
    (∀ (k : Issue) record, (renameRun r run).pending[k]? = some record → RecordListed program record) ∧
      ∀ (x : ScopeOccurrenceId) record, (renameRun r run).running[x]? = some record → RecordListed program record := by
  refine ⟨fun k record found => ?_, fun x record found => ?_⟩
  · obtain ⟨old, kept, was, -, rfl⟩ := renameRecords_of (show (renameRecords r (renameCompensable r) run.pending)[k]? =
      some record from found)
    exact listed_renameCompensable r (held kept (.inr ⟨run, member, .inl ⟨old, was⟩⟩))
  · have found' : (run.running.toList.foldl (fun (renamed : TreeMap ScopeOccurrenceId Compensable compare) e =>
        renamed.insert (renameScope r e.1) (renameCompensable r e.2)) ∅)[x]? = some record := by
      unfold renameRun at found
      rw [Std.ExtTreeMap.foldl_eq_foldl_toList] at found
      exact found
    rcases foldl_insert_getElem? (fun e : ScopeOccurrenceId × Compensable => renameScope r e.1)
        (fun e => renameCompensable r e.2) _ ∅ x record found' with empty | ⟨e, inside, rfl⟩
    · simp at empty
    · exact listed_renameCompensable r
        (held e.2 (.inr ⟨run, member, .inr ⟨e.1, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp inside⟩⟩))

/-- **The commit's renaming keeps the slot listed**: it renames keys, never a subject or handler. -/
theorem listed_renameSlots {program : Program} (r : Issue → Issue) {slots : FeatureSlots}
    (held : HandlersListed program slots.compensation) : HandlersListed program (renameSlots r slots).compensation := by
  rw [renameSlots_eq]
  have found : ∀ run ∈ touchedRunsOf slots.compensation, run ∈ slots.compensation.runs := fun run inside => by
    unfold touchedRunsOf at inside
    obtain ⟨e, eIn, rfl⟩ := List.mem_map.mp inside
    rw [runs_eq, mem_runList]
    simpa [RunRecord.toRun, CompensationRun.key, CompensationRun.toRecord] using mem_touchedFound eIn
  have runs : HandlersListed program (slots.compensation.moveRuns (touchedRunsOf slots.compensation)
      ((touchedRunsOf slots.compensation).map (renameRun r))) := by
    rw [moveRuns_def]
    refine listed_foldl_putRun _ (fun run inside => ?_) _ (listed_foldl_removeRun _ _ held)
    obtain ⟨old, oldIn, rfl⟩ := List.mem_map.mp inside
    exact listed_renameRun r held (found old oldIn)
  refine listed_retainedBy runs rfl fun k record at_ => ?_
  unfold renameRetained at at_
  rw [Keyed.moveFound_def] at at_
  rcases foldl_insert_getElem? (fun e : Issue × Compensable => e.1) (fun e => e.2) _ _ k record at_ with
    old | ⟨e, inside, rfl⟩
  · rw [Keyed.eraseFound_getElem?] at old
    split at old
    · cases old
    · exact held record (.inl ⟨k, old⟩)
  · obtain ⟨found, foundIn, rfl⟩ := List.mem_map.mp inside
    unfold touchedRetainedOf at foundIn
    exact listed_renameCompensable r (held found.2 (.inl ⟨found.1, mem_touchedFound foundIn⟩))

#print axioms listed_renameSlots

/-! ## Application on R-07's real run (C9) and the negative controls -/

/-- The records the slot holds, as a list. -/
def heldList (c : Compensations) : List Compensable :=
  c.retained.values ++ c.runs.flatMap fun run => run.pending.values ++ run.running.values

theorem holds_of_heldList {c : Compensations} {record : Compensable} (member : record ∈ heldList c) : Holds c record := by
  unfold heldList at member
  rcases List.mem_append.mp member with retained | runs
  · exact .inl (Keyed.mem_values_iff.mp retained)
  · obtain ⟨run, inside, at_⟩ := List.mem_flatMap.mp runs
    rcases List.mem_append.mp at_ with pending | running
    · exact .inr ⟨run, inside, .inl (Keyed.mem_values_iff.mp pending)⟩
    · exact .inr ⟨run, inside, .inr (Keyed.mem_values_iff.mp running)⟩

theorem heldList_of_holds {c : Compensations} {record : Compensable} (holds : Holds c record) : record ∈ heldList c := by
  unfold heldList
  rcases holds with ⟨k, found⟩ | ⟨run, inside, ⟨k, found⟩ | ⟨x, found⟩⟩
  · exact List.mem_append_left _ (Keyed.mem_values_iff.mpr ⟨k, found⟩)
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨run, inside, List.mem_append_left _
      (Keyed.mem_values_iff.mpr ⟨k, found⟩)⟩)
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨run, inside, List.mem_append_right _
      (Keyed.mem_values_iff.mpr ⟨x, found⟩)⟩)

def listedByB (program : Program) (subject : ElementId) (handler : Option ElementId) : Bool :=
  handler.all fun h => program.elements.any fun element =>
    element.header.id == subject && element.envelope?.any (·.compensationHandlers.contains h)

theorem listedBy_iff (program : Program) (subject : ElementId) (handler : Option ElementId) :
    listedByB program subject handler = true ↔ ListedBy program subject handler := by
  unfold listedByB ListedBy
  cases handler with
  | none => simp
  | some h =>
    simp only [Option.all_some, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Option.any_eq_true,
      List.contains_iff_mem, Option.some.injEq, forall_eq']

/-- The slot invariant decided. -/
def listedB (program : Program) (c : Compensations) : Bool :=
  (heldList c).all fun record => listedByB program record.subject record.handler &&
    record.children.values.all fun child => listedByB program child.subject child.handler

theorem listed_of_B {program : Program} {c : Compensations} (decided : listedB program c = true) :
    HandlersListed program c := fun record holds => by
  have one := List.all_eq_true.mp decided record (heldList_of_holds holds)
  simp only [Bool.and_eq_true, List.all_eq_true] at one
  exact ⟨(listedBy_iff _ _ _).mp one.1, fun child inside => (listedBy_iff _ _ _).mp (one.2 child inside)⟩

theorem toOption_ok {ε α : Type} {x : Except ε α} {a : α} (h : x.toOption = some a) : x = .ok a := by
  cases x with
  | ok v => simp [Except.toOption] at h; rw [h]
  | error e => simp [Except.toOption] at h

/-- R-07's stimuli: start, `complete T`, the handler job's `timerFire`, `complete KT`. -/
def r07Stimuli : String :=
  "{\"stimuli\":[{\"kind\":\"start\",\"instanceId\":\"I\",\"commandId\":\"c0\",\"variables\":[]}," ++
  "{\"kind\":\"command\",\"commandId\":\"c1\",\"occurrence\":{\"processInstanceId\":\"I\",\"elementId\":\"T\",\"activation\":1},\"action\":{\"kind\":\"completeUserTask\",\"values\":[]}}," ++
  "{\"kind\":\"timerFire\",\"commandId\":\"c2\",\"logicalTimeMs\":0,\"occurrence\":{\"processInstanceId\":\"I\",\"elementId\":\"K\",\"activation\":1,\"role\":\"job\"}}," ++
  "{\"kind\":\"command\",\"commandId\":\"c3\",\"occurrence\":{\"processInstanceId\":\"I\",\"elementId\":\"KT\",\"activation\":1},\"action\":{\"kind\":\"completeUserTask\",\"values\":[]}}]}"

def readFour (text : String) : Except String (Program × Input × Input × Input × Input) := do
  let p ← Codec.programFromJson (← Codec.parseStrict text)
  let [(_, i, _), (_, j, _), (_, k, _), (_, l, _)] ← Run.stimuliFromJson (← Codec.parseStrict r07Stimuli) | .error "input"
  pure (p, i, j, k, l)

def rFour := (readFour (include_str "../k5b-reasonc/fixtures/r07.program.json")).toOption.get (by native_decide)
def pr : Program := rFour.1
def r1 : State := (Step.step Registry.hooks pr none rFour.2.1).toOption.get (by native_decide)
def r2 : State := (Step.step Registry.hooks pr (some r1) rFour.2.2.1).toOption.get (by native_decide)
def r3 : State := (Step.step Registry.hooks pr (some r2) rFour.2.2.2.1).toOption.get (by native_decide)
def r4 : State := (Step.step Registry.hooks pr (some r3) rFour.2.2.2.2).toOption.get (by native_decide)

theorem r07_admitted : AdmissionRegistry.admit pr = none := by native_decide
theorem ran1 : Step.step Registry.hooks pr none rFour.2.1 = .ok r1 := toOption_ok (Option.some_get _).symm
theorem ran2 : Step.step Registry.hooks pr (some r1) rFour.2.2.1 = .ok r2 := toOption_ok (Option.some_get _).symm
theorem ran3 : Step.step Registry.hooks pr (some r2) rFour.2.2.2.1 = .ok r3 := toOption_ok (Option.some_get _).symm

/-- The invariant holds at each state of R-07's run (decided on the reached states, not derived along the run). -/
theorem r07_listed : HandlersListed pr r1.slots.compensation ∧ HandlersListed pr r2.slots.compensation ∧
    HandlersListed pr r3.slots.compensation ∧ HandlersListed pr r4.slots.compensation :=
  ⟨listed_of_B (by native_decide), listed_of_B (by native_decide), listed_of_B (by native_decide),
    listed_of_B (by native_decide)⟩

/-- The run is not vacuous: `r2` holds `P`'s record, running with handler `K`, and `r3` still does. -/
def kRecord (s : State) : Option Compensable := (heldList s.slots.compensation).find? (·.handler == some ⟨"K"⟩)

theorem r07_held : (kRecord r1).isNone ∧ (kRecord r2).isSome ∧ (kRecord r3).isSome ∧ (kRecord r4).isNone ∧
    (r2.slots.compensation.runs.any fun run => run.running.values.any (·.handler == some ⟨"K"⟩)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- **The C9 application**: at `r2`, the committed state the second registered step reaches from R-07's admitted
program, the running record's handler `handles`, derived through the admission bridge (`listedHandle_of_admit`
applied to the real admission proof) and the slot invariant, not decided directly. -/
theorem r2_handles : handles pr ((kRecord r2).get r07_held.2.1).handler.get! = true := by
  have found := List.find?_some (Option.some_get r07_held.2.1).symm
  have member := List.mem_of_find?_eq_some (Option.some_get r07_held.2.1).symm
  simp only [beq_iff_eq] at found
  rw [found]
  exact handles_of_held (listedHandle_of_admit r07_admitted) r07_listed.2.1 (holds_of_heldList member) found

theorem r2_steps_formed : WellFormed pr r2 :=
  (Kernel.Proofs.Step.registered_stepKeeps pr rFour.2.2.1 r1 r2
    (Kernel.Proofs.Step.registered_startIs pr rFour.2.1 r1 ran1) ran2).formed

/-! ### Negative controls: each must fail -/

def tId : ElementId := ⟨"T"⟩
def kId : ElementId := ⟨"K"⟩

/-- A record of `T` naming `T` as its handler, which no envelope lists. -/
def bogus : Compensable :=
  { (kRecord r2).get r07_held.2.1 with subject := tId, handler := some tId, completion := .committed 999, children := ∅ }

/-- A record of `T` naming `K`, which `P` lists but `T` does not: the invariant reads the subject's own list. -/
def crossed : Compensable :=
  { (kRecord r2).get r07_held.2.1 with subject := tId, handler := some kId, completion := .committed 998, children := ∅ }

def inject (s : State) (record : Compensable) : Compensations :=
  { s.slots.compensation with retained := s.slots.compensation.retained.insert record.completion record }

theorem inject_holds (s : State) (record : Compensable) : Holds (inject s record) record :=
  .inl ⟨record.completion, by simp [inject]⟩

theorem unlisted_of_B {program : Program} {subject : ElementId} {handler : Option ElementId}
    (decided : listedByB program subject handler = false) : ¬ ListedBy program subject handler := fun listed => by
  rw [(listedBy_iff _ _ _).mpr listed] at decided; cases decided

/-- Control 1: injecting `bogus` breaks the invariant, and the checker says so. -/
theorem control_bogus : ¬ HandlersListed pr (inject r2 bogus) ∧ listedB pr (inject r2 bogus) = false :=
  ⟨fun held => unlisted_of_B (by native_decide) (held bogus (inject_holds r2 bogus)).1, by native_decide⟩

/-- Control 2: `K` under the wrong subject breaks it too. -/
theorem control_crossed : ¬ HandlersListed pr (inject r2 crossed) ∧ listedB pr (inject r2 crossed) = false :=
  ⟨fun held => unlisted_of_B (by native_decide) (held crossed (inject_holds r2 crossed)).1, by native_decide⟩

/-- Control 3: `T` is no handler, so the consumer has nothing to conclude from it. -/
theorem control_T : handles pr tId = false := by native_decide

/-- Control 4: without the new admission check the bridge's conclusion is false. `pt`, the timer-handler program
admission now refuses, lists `K` as `P`'s handler while `K` is a Timer Event Sub-Process. -/
def tFour := (readFour (include_str "../k5b-reasonc/fixtures/r07timer.program.json")).toOption.get (by native_decide)
def pt : Program := tFour.1

theorem control_pt : AdmissionRegistry.admit pt = some "compensation.handlerEventSubProcessStart" ∧ ¬ ListedHandle pt := by
  refine ⟨by native_decide, fun listed => ?_⟩
  have pMember : ((pt.element? ⟨"P"⟩).get (by native_decide)) ∈ pt.elements := Laws.IL.element?_mem (Option.some_get _).symm
  have enveloped : ((pt.element? ⟨"P"⟩).get (by native_decide)).envelope? =
      some ((((pt.element? ⟨"P"⟩).get (by native_decide)).envelope?).get (by native_decide)) := (Option.some_get _).symm
  have listedK : kId ∈ ((((pt.element? ⟨"P"⟩).get (by native_decide)).envelope?).get (by native_decide)).compensationHandlers :=
    List.contains_iff_mem.mp (by native_decide)
  have := listed _ pMember _ enveloped kId listedK
  have no : handles pt kId = false := by native_decide
  rw [no] at this
  cases this

#print axioms r07_listed
#print axioms r2_handles
#print axioms r2_steps_formed
#print axioms control_bogus
#print axioms control_crossed
#print axioms control_pt

/-! ## The consumer: fill (d)'s begin and job placement -/

theorem selfReason_of_handles {program : Program} {work : Continuation} {handler : ElementId}
    (handled : handles program handler = true) : selfReason program work handler = true := by
  simp [selfReason, handled]

/-- A handler's begin in a context of its own element is placed (`BeginPlaced`), whatever its continuation, once the
handler `handles`: what `RunsOps.begin`'s fill for `Nests` needs, with `handled` the one premise no current field supplies. -/
theorem begin_placed_of_handles {program : Program} {s : State} {handler : ElementId} {context : ScopeOccurrenceId}
    {work : Continuation} (own : ∀ entry ∈ s.scopes, entry.id = context → entry.element = some handler)
    (handled : handles program handler = true) :
    BeginPlaced program s { element := handler, scope := context, continuation := work } :=
  ⟨fun holder member named => .lies (.self (own holder member named) (selfReason_of_handles handled)),
    fun _ _ none_ => by cases none_⟩

/-- The handler job's reservation (`openHandlerJob`, `.flow`) in the context is placed the same way. -/
theorem job_placed_of_handles {program : Program} {s : State} {handler : ElementId} {context : ScopeOccurrenceId}
    (own : ∀ entry ∈ s.scopes, entry.id = context → entry.element = some handler)
    (handled : handles program handler = true) : PlacedAt program s .flow context handler :=
  fun holder member named => .lies (.self (own holder member named) (selfReason_of_handles handled))

#print axioms begin_placed_of_handles

/-- A handler that `handles` passes `beginHandler`'s two checks, so with the slot invariant the invariant failures
`compensation-handler-missing` and `compensation-handler-not-activity` are unreachable on an admitted program (the
two class-O rows of the invariant-check register). -/
theorem handles_checks {program : Program} {h : ElementId} (handled : handles program h = true) :
    ∃ element, program.element? h = some element ∧ (element.activity?.isNone && element.scope?.isNone) = false := by
  unfold handles at handled
  cases found : program.element? h with
  | none => rw [found] at handled; cases handled
  | some element =>
    refine ⟨element, rfl, ?_⟩
    rw [found] at handled
    cases element <;> simp_all [Element.activity?, Element.scope?, Element.isCompensationActivity, Element.envelope?]

#print axioms handles_checks

end K5bCFills
