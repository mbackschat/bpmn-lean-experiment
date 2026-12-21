module

public import Kernel.Laws.Step
public import Kernel.Laws.Data
public import Kernel.Laws.State.Chain
public import Kernel.Laws.State.Variables

/-! # Proofs: the former lanes (P7)

The former theorems of the rows that stayed `done` on lanes of the deleted library
([status map](../../docs/kernel/KERNEL-STATUS-MAP.md#open-proof-lanes)), restated over `Laws.Data` against `Step`, as
P3's or P6's statements, or closed as not applicable with the reason ([PLAN, P7](../../docs/PLAN.md#proof-wave)).
Each statement is over a hooks parameter and closes when `Kernel.Proofs.Step` proves it of `Registry.hooks`; its state
premise is `Laws.State.WellFormed`.

The statements are split by what they read, and no module of them imports another: this module the frames a scope
occurrence reads and writes (`Laws.Data`); `Kernel.Proofs.Former.Values` the value domain and failed mapping sources
(`Laws.Data.Values`); `Kernel.Proofs.Former.Calls` a Call's own hooks and the identities of the instances it calls.
P6's corollary is `Kernel.Proofs.Concurrency.endBesideEntry`.

Each former theorem by row, and what it is here:

- PC-DATA-01: encoding then decoding an admitted canonical value preserves it. Not applicable: wire admission and the
  codecs have no counterpart in `Step`; guard 11's codec round trips cover them.
- PC-DATA-01: cloning preserves value equality without aliasing. Not applicable: Lean values are immutable, so no `Step`
  state aliases another.
- PC-DATA-01: a rejected command preserves the committed state. Not applicable: a rejected `Step.step` returns no state,
  so the host keeps the before-state by the outcome's type.
- PC-DATA-01: bound checks reject before partial writes. Restated: `ValuesRejectedWhole`
  (`Kernel.Proofs.Former.Values`).
- PC-HUM-04: pass-through lowering and its admission checks. Not applicable: there is no lowering; a pass-through Task
  runs as an Activity through `Step`'s one pipeline.
- PC-HUM-04: the closure burst bound (never proved). Not applicable: `Step.closureBound` and `Step.closureWorkBound`
  make an overlong closure `unsupported`, dynamic-only.
- PC-HUM-04: `prepared_end_declared_entry_pair` (`DTB-COMMUTE-01`). Restated as a corollary of P6's
  `Proofs.Concurrency.SchedulesAgree` under `Laws.Flow.Apart`, `Proofs.Concurrency.endBesideEntry`; open while that
  theorem is (#163).
- PC-SCOPE-04: `invokeState?_installs_snapshot`, `copyValues?_absent_is_null` (`CVM-IN-01`). Restated:
  `CallInstallsSnapshot` (`Kernel.Proofs.Former.Calls`) and `FailedSourcesRead` (`Kernel.Proofs.Former.Values`).
  `CallInstallsSnapshot` is stated for a program whose called processes declare no start listener (listener design D9).
- PC-SCOPE-04: the read, write and owner isolation lemmas (`CVM-ISOLATE-01`). Restated: `CalledReadsIsolated`,
  `CalledWritesIsolated`.
- PC-SCOPE-04: `returnState?_writes_outputs_from_caller` (`CVM-OUT-01`). Restated: `OutputsAtNearestOwner` and, for a
  Scope's item, `OutputsAtDeclaringOccurrence`.
- PC-SCOPE-04: `returnState?_retires_called_frames` (`CVM-RETIRE-01`). Restated as P3's
  `Proofs.Cancellation.SubtreeRemoved` of the called root. A called root created and removed within one input is not
  covered, since the theorem reads the before-state's scope occurrences.
- PC-SCOPE-05: invocation keeps call associations valid and creates exactly the derived identity. Restated:
  `CalledIdentityUnique` (`Kernel.Proofs.Former.Calls`).
- PC-SCOPE-05: return continues exactly its caller and keeps every other record, root, wait and token
  (`CALLN-RETURN-01`, `CALLN-OUTSIDE-01`). Restated: `ReturnContinuesCaller` (`Kernel.Proofs.Former.Calls`), stated for a
  program whose called processes declare no end listener (listener design D9).
- PC-SCOPE-05: a called root with a live nested record is not quiescent (`CALLN-NEST-01`). Restated:
  `NestedCallKeepsRootBusy`.
- PC-SCOPE-05: removing a returned called tree keeps everything outside it. Restated as P3's
  `Proofs.Cancellation.SubtreeRemoved` of the called root; removing the Call's occurrence leaves the called root by
  `State.leaveScope`, which keeps what lies outside it (`Laws.State.leaveScope_left`).
- PC-SCOPE-05: the Stage B lift of the parentless-caller premise. Not applicable: the kernel derives called identities
  from the caller's identity (`State.calledInstanceId`) and has no parentless-root premise.

Model premises cite their refusal codes where admission enforces one; that admission enforces them stays scenario
evidence. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.Former

open Kernel
open Kernel.Laws.State (WellFormed Within CalledRoot InstanceRoot)

/-- PC-SCOPE-04 (`CVM-ISOLATE-01`): a read from inside a called instance sees only frames inside it, never its caller's
(`Laws.Data.Reads` over the visible bindings). -/
def CalledReadsIsolated : Prop :=
  ∀ (program : Program) (state : State) (scope root : ScopeOccurrenceId) (binding : String × Value),
    WellFormed program state → CalledRoot state root → Within state scope root → binding ∈ state.visible program scope →
    ∃ frame entries, state.variables[frame]? = some entries ∧ Within state scope frame ∧ Within state frame root ∧
      binding ∈ entries.toList

/-- PC-SCOPE-04 (`CVM-ISOLATE-01`): a write from inside a called instance changes no frame outside it
(`Laws.Data.OthersKept`). Stated of `Hooks.writeOutputs`. -/
def CalledWritesIsolated (hooks : Hooks) : Prop :=
  ∀ (ctx : Ctx) (scope root : ScopeOccurrenceId) (writes : List (String × Value)) (writer : Writer) (state after : State),
    WellFormed ctx.program state → CalledRoot state root → Within state scope root →
    hooks.writeOutputs ctx scope writes writer state = .ok after →
    ∀ x entries, state.variables[x]? = some entries → ¬ Within state x root → after.variables[x]? = some entries

/-- PC-SCOPE-04 (`CVM-OUT-01`): an outward write of a name that no occurrence of an item's Scope on the way declares
lands at the nearest scope occurrence that declares the name, within the writer's instance (`Laws.Data.WritesNearest`).
Stated of `Hooks.writeOutputs` for one write, as a Call's return makes from the caller's position.

P0 stated it for any `root` and any name, which is false twice. A free `root`, the process root, makes it claim a
caller's frame from inside a called instance, while the search for the owner stops at the called root: a callee
writing `x = 99` while its caller binds `x = 1` writes its own root, and the caller keeps `1` (CVM-OUT-01, "within the
writer's instance"). And for an item a Scope declares it claims the nearest frame binding the name, while the write
lands in the item's declaring occurrence: a Sub-Process declaring `P` with no value yet, inside a root binding `P`,
receives the write and the root keeps its value (BPMN 2.0.2 §10.4.1; DATA-SEMANTICS-SPEC "Scope data"). So `root` is the
writer's instance root (`Laws.State.InstanceRoot`) and no occurrence of the item's Scope lies on the way; the item's
own clause is `OutputsAtDeclaringOccurrence`. -/
def OutputsAtNearestOwner (hooks : Hooks) : Prop :=
  ∀ (ctx : Ctx) (scope root owner : ScopeOccurrenceId) (name : String) (value : Value) (source : WriteSource)
    (state after : State),
    WellFormed ctx.program state → InstanceRoot state scope root →
    (∀ element, ctx.program.itemScope? name = some element → ∀ target, Within state scope target →
      Within state target root → ¬ Laws.Data.OccurrenceOf state target element) →
    Laws.Data.NearestOwner state root scope name owner →
    hooks.writeOutputs ctx scope [(name, value)] { rule := .outward, source } state = .ok after →
    Laws.Data.WritesNearest root scope name value owner state after

/-- PC-SCOPE-04 (`CVM-OUT-01`, BPMN 2.0.2 §10.4.1, DATA-SEMANTICS-SPEC "Scope data"): an outward write of an item a
Scope declares lands in the item's declaring occurrence within the writer's instance, whether that frame binds it yet
or not and whatever a nearer or outer frame binds (`Laws.Data.WritesItem`). Stated of `Hooks.writeOutputs` for one
write. The instance bound is needed: `Laws.Data.WritesItem` has none, and the search for the declaring occurrence stops
at a called root, so from inside a called instance an enclosing Scope of the caller is never written. -/
def OutputsAtDeclaringOccurrence (hooks : Hooks) : Prop :=
  ∀ (ctx : Ctx) (scope root target : ScopeOccurrenceId) (element : ElementId) (name : String) (value : Value)
    (source : WriteSource) (state after : State),
    WellFormed ctx.program state → InstanceRoot state scope root → ctx.program.itemScope? name = some element →
    Laws.Data.DeclaringOccurrence state scope element target → Within state target root →
    hooks.writeOutputs ctx scope [(name, value)] { rule := .outward, source } state = .ok after →
    Laws.Data.WritesItem scope element name value target state after

/-- PC-SCOPE-05 (`CALLN-NEST-01`): a scope occurrence with a live child, a nested Call's root among them, is never the
idle scope occurrence the closure completes (`Laws.Scopes.Idle`), in every state whose busy index counts it, as every
well-formed state's does (`Laws.State.WellFormed.busy`). -/
def NestedCallKeepsRootBusy : Prop :=
  ∀ (ctx : Ctx) (state : State) (scope child : ScopeOccurrence), Laws.State.BusyCounted state →
    Step.idleScope? ctx state = some scope → child ∈ state.scopes → child.parent ≠ some scope.id

/-! ## Proofs

Generic in the hooks: a statement of `Hooks.writeOutputs` holds of every hooks record whose `writeOutputs` is Data's
(`Laws.Data.write_outward`), and `NestedCallKeepsRootBusy` of every `Laws.Step.StateFacts`; `Kernel.Proofs.Step`
instantiates them at `Registry.hooks`. What the searches find is `Kernel.Laws.State.Chain`'s. -/

open Kernel.Laws.State (scopeIds instanceRoot_spec owner?_spec declaring?_spec visible_spec)

/-- What a write does beside its `State.setVariable` (`Laws.Data.Noted`) changes no variable and no scope occurrence. -/
private theorem noted_same {s noted : State} (note : Laws.Data.Noted s noted) :
    noted.variables = s.variables ∧ noted.scopes = s.scopes := by
  cases note with
  | recorded facts => rw [Laws.State.recordWrites_eq]; exact ⟨rfl, rfl⟩
  | held target name => rw [Laws.State.holdTransient_eq]; exact ⟨rfl, rfl⟩

private theorem noted_wellFormed {program : Program} {s noted : State} (note : Laws.Data.Noted s noted)
    (formed : WellFormed program s) : WellFormed program noted := by
  cases note with
  | recorded facts => exact Laws.State.recordWrites_wellFormed formed facts
  | held target name => exact Laws.State.holdTransient_wellFormed formed target name

/-- A write lands as one `State.setVariable`, which binds the name to the value alone in the target's frame and keeps
every other frame. -/
private theorem setVariable_writes {s noted : State} (note : Laws.Data.Noted s noted) (offered : Bool)
    (target : ScopeOccurrenceId) (name : String) (value : Value) :
    Laws.Data.HoldsOnly (noted.setVariableAs offered target name value) target name value ∧
      Laws.Data.OthersKept s (noted.setVariableAs offered target name value) target := by
  unfold Laws.Data.HoldsOnly Laws.Data.OthersKept
  rw [Laws.State.setVariableAs_variables, Laws.State.setVariable_variables, (noted_same note).1]
  refine ⟨⟨Std.ExtTreeMap.mem_insert_self, fun entries found => ?_⟩, fun x other => ?_⟩
  · rw [Std.ExtTreeMap.getElem?_insert_self] at found
    rw [← Option.some.inj found, Std.ExtTreeMap.getElem?_insert_self]
  · rw [Std.ExtTreeMap.getElem?_insert, ite_eq_right (by rw [Std.LawfulEqCmp.compare_eq_iff_eq]; exact fun same => other same.symm)]

/-- An outward write of Data from a scope occurrence lands within its process instance. -/
private theorem outward_within {program : Program} {s : State} (formed : WellFormed program s)
    {scope root : ScopeOccurrenceId} (inInstance : InstanceRoot s scope root) (name : String) :
    Within s (((program.itemScope? name).bind (s.declaring? scope) <|> s.owner? scope name).getD (s.instanceRoot scope))
      root := by
  have present := inInstance.1.present (inInstance.present formed)
  have viaOwner : Within s ((s.owner? scope name).getD (s.instanceRoot scope)) root := by
    cases owned : s.owner? scope name with
    | some owner => exact ((owner?_spec formed inInstance name owner).mp owned).2.1
    | none =>
      rw [Option.getD_none, Laws.State.InstanceRoot.unique formed (instanceRoot_spec formed present) inInstance]
      exact .refl _
  cases item : program.itemScope? name with
  | none => exact viaOwner
  | some element =>
    cases atTarget : s.declaring? scope element with
    | none => simpa [atTarget] using viaOwner
    | some target =>
      simpa [atTarget] using ((declaring?_spec formed inInstance element target).mp atTarget).2.1

theorem calledReadsIsolated : CalledReadsIsolated := by
  intro program state scope root binding formed called within seen
  have present := within.present (by
    obtain ⟨entry, member, named, _⟩ := called
    exact named ▸ List.mem_map.mpr ⟨entry, member, rfl⟩)
  have inInstance := instanceRoot_spec formed present
  obtain ⟨frame, entries, found, rest⟩ := visible_spec formed inInstance seen
  obtain ⟨down, up, bound, _⟩ := rest
  exact ⟨frame, entries, found, down, up.trans (inInstance.within formed within called), bound⟩

/-- Writes that each land within the called instance rooted at `root`, on the state the earlier ones left, keep every
frame outside it. -/
private theorem outside_kept {program : Program} {scope root x : ScopeOccurrenceId} {entries : Variables}
    (offered : Bool) (target : State → String × Value → ScopeOccurrenceId) (noted : State → String × Value → State)
    (notes : ∀ s binding, Laws.Data.Noted s (noted s binding))
    (lands : ∀ s binding, WellFormed program s → CalledRoot s root → Within s scope root → Within s (target s binding) root) :
    ∀ (writes : List (String × Value)) (s : State), WellFormed program s → CalledRoot s root → Within s scope root →
      s.variables[x]? = some entries → ¬ Within s x root →
      (writes.foldl (fun s binding => (noted s binding).setVariableAs offered (target s binding) binding.1 binding.2)
        s).variables[x]? = some entries := by
  intro writes
  induction writes with
  | nil => intro _ _ _ _ member _; exact member
  | cons binding rest ih =>
    intro s formed called within member outside
    rw [List.foldl_cons]
    have rootPresent : root ∈ scopeIds s := by
      obtain ⟨entry, inside, named, _⟩ := called
      exact named ▸ List.mem_map.mpr ⟨entry, inside, rfl⟩
    have landed := lands s binding formed called within
    have scopes := (Laws.State.setVariableAs_frame (noted s binding) offered (target s binding) binding.1 binding.2).1.trans
      (noted_same (notes s binding)).2
    exact ih _ (Laws.State.setVariableAs_wellFormed (noted_wellFormed (notes s binding) formed)
        (by unfold scopeIds; rw [(noted_same (notes s binding)).2]; exact landed.present rootPresent))
      (by rw [CalledRoot, scopes]; exact called) (within.congr scopes)
      (((setVariable_writes (notes s binding) offered _ binding.1 binding.2).2 x fun same => outside (same ▸ landed)).trans member)
      fun inside => outside (inside.congr scopes.symm)

theorem calledWritesIsolated {hooks : Hooks} (data : hooks.writeOutputs = Feature.Data.writeOutputs) :
    CalledWritesIsolated hooks := by
  intro ctx scope root writes writer state after formed called within ran x entries member outside
  rw [data] at ran
  rw [Laws.Data.write_outward ran]
  refine outside_kept (Feature.Data.offers ctx writer) (fun s binding => match writer.rule with
    | .own => scope
    | .outward => ((ctx.program.itemScope? binding.1).bind (s.declaring? scope) <|> s.owner? scope binding.1).getD
        (s.instanceRoot scope)) _ (fun s binding => by split <;> first | exact .held _ _ | exact .recorded _)
    (fun s binding formed called within => ?_) writes state formed called within member outside
  have rootPresent : root ∈ scopeIds s := by
    obtain ⟨entry, inside, named, _⟩ := called
    exact named ▸ List.mem_map.mpr ⟨entry, inside, rfl⟩
  have inInstance := instanceRoot_spec formed (within.present rootPresent)
  cases writer.rule with
  | own => exact within
  | outward => exact (outward_within formed inInstance binding.1).trans (inInstance.within formed within called)

theorem outputsAtNearestOwner {hooks : Hooks} (data : hooks.writeOutputs = Feature.Data.writeOutputs) :
    OutputsAtNearestOwner hooks := by
  intro ctx scope root owner name value source state after formed inInstance unscoped nearest ran
  rw [data] at ran
  rw [Laws.Data.write_outward ran]
  simp only [List.foldl_cons, List.foldl_nil, List.contains_nil, Bool.false_eq_true, ite_false]
  have undeclared : (ctx.program.itemScope? name).bind (state.declaring? scope) = none := by
    cases item : ctx.program.itemScope? name with
    | none => rfl
    | some element =>
      cases atTarget : state.declaring? scope element with
      | none => simp [atTarget]
      | some target =>
        obtain ⟨down, up, occurs, _⟩ := (declaring?_spec formed inInstance element target).mp atTarget
        exact absurd occurs (unscoped element item target down up)
  have owned : state.owner? scope name = some owner := (owner?_spec formed inInstance name owner).mpr nearest
  rw [undeclared, owned]
  exact fun _ => setVariable_writes (.recorded _) _ owner name value

theorem outputsAtDeclaringOccurrence {hooks : Hooks} (data : hooks.writeOutputs = Feature.Data.writeOutputs) :
    OutputsAtDeclaringOccurrence hooks := by
  intro ctx scope root target element name value source state after formed inInstance item declaring inside ran
  rw [data] at ran
  rw [Laws.Data.write_outward ran]
  simp only [List.foldl_cons, List.foldl_nil, List.contains_nil, Bool.false_eq_true, ite_false]
  have atTarget : state.declaring? scope element = some target :=
    (declaring?_spec formed inInstance element target).mpr ⟨declaring.1, inside, declaring.2⟩
  rw [item]
  simp only [Option.bind_some, atTarget]
  exact fun _ => setVariable_writes (.recorded _) _ target name value

theorem nestedCallKeepsRootBusy (facts : Laws.Step.StateFacts) : NestedCallKeepsRootBusy :=
  fun _ _ _ child counted idle member => Laws.Step.idleScope?_childless facts counted idle child member

end Kernel.Proofs.Former
