module

public import Kernel.Proofs.Concurrency.EqualAt
import all Kernel.State
import all Kernel.State.Busy
import all Kernel.Step
import all Kernel.Step.Begin

/-! # Spike: a token's begin is local

Taking the token, entering the unit and beginning the occurrence write only cells the unit owns, and read besides them
what names the place: the scope occurrences above, the occurrences that own them, and the instance (`Placed`). Every unit
that moves a token opens so, whatever the element. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step

/-- A step that never fails, cell by cell: it writes the cell, the same in both, or leaves it in both. -/
theorem LocalAt.step {α : Type} {Holds : State → Prop} {w : State → State × α} {F : Footprint} {s : State}
    (covers : ∀ c, F.writes c → ¬ c.Scan → F.reads c)
    (cells : ∀ s', Holds s' → (∀ c, F.reads c → c.Agree s s') → (w s').2 = (w s).2 ∧
      ∀ c : Cell, (F.writes c ∧ ((c.Scan → c.Agree s s') → c.Agree (w s).1 (w s').1)) ∨ (c.Agree s (w s).1 ∧ c.Agree s' (w s').1)) :
    LocalAt Holds (fun s => .ok (w s)) F s :=
  LocalAt.write fun s' atS' agree => by
    obtain ⟨same, each⟩ := cells s' atS' agree
    refine ⟨same, fun c => ⟨fun written before => ?_, fun unwritten => ?_⟩⟩
    · rcases each c with ⟨_, made⟩ | ⟨one, two⟩
      · exact made before
      · refine one.symm.trans (Cell.Agree.trans ?_ two)
        by_cases scan : c.Scan
        · exact before scan
        · exact agree c (covers c written scan)
    · rcases each c with ⟨written, _⟩ | kept
      · exact absurd written unwritten
      · exact kept

/-- What names a scope occurrence's place: those above it, the occurrences owning them and where those stand. -/
inductive Placed (s : State) (base : ScopeOccurrenceId) : Cell → Prop where
  | scope {x} : Above base x → Placed s base (.scope x)
  | owner {x entry o} : Above base x → s.scopeMap[x]? = some entry → entry.occurrence = some o → Placed s base (.record o)
  | home {x entry o owner y} : Above base x → s.scopeMap[x]? = some entry → entry.occurrence = some o →
      s.occurrenceMap[o]? = some owner → Above owner.scope y → Placed s base (.scope y)
  | instanceId : Placed s base .instanceId

theorem Placed.congr {s t : State} {base : ScopeOccurrenceId} {c : Cell} (scopes : t.scopeMap = s.scopeMap)
    (records : ∀ (x : ScopeOccurrenceId) (entry : ScopeOccurrence) (o : OccurrenceId) (owner : Occurrence), s.scopeMap[x]? = some entry →
      entry.occurrence = some o → t.occurrenceMap[o]? = some owner → s.occurrenceMap[o]? = some owner)
    (placed : Placed t base c) : Placed s base c := by
  cases placed with
  | scope above => exact .scope above
  | owner above found owned => exact .owner above (scopes ▸ found) owned
  | home above found owned stands at_ => exact .home above (scopes ▸ found) owned (records _ _ _ _ (scopes ▸ found) owned stands) at_
  | instanceId => exact .instanceId

theorem keyOf_seen {occurrence : Occurrence} {s s' : State} (agree : ∀ c, Chain occurrence.scope c → c.Agree s s')
    (named : Cell.instanceId.Agree s s') : s'.keyOf occurrence = s.keyOf occurrence := by
  simp only [State.keyOf, instanceOf_seen agree named]

theorem parentKey_seen {base : ScopeOccurrenceId} {s s' : State} (agree : ∀ c, Placed s base c → c.Agree s s') :
    s'.parentKey base = s.parentKey base := by
  have walk : ∀ segments (x : ScopeOccurrenceId) (same : x.segments = segments), Above base x →
      State.parentKey.go s' segments x same = State.parentKey.go s segments x same := by
    intro segments
    induction segments with
    | nil => intro x same above; simp only [State.parentKey.go]
    | cons segment rest ih =>
      intro x same above
      have next := ih (x.up same) rfl (above_up same above)
      have here : s'.scopeOf? x = s.scopeOf? x := by
        have := agree _ (.scope above)
        simp only [Cell.Agree] at this
        simp only [State.scopeOf?, this]
      simp only [State.parentKey.go, here, next]
      cases found : s.scopeOf? x with
      | none => rfl
      | some entry =>
        have held : s.scopeMap[x]? = some entry := (Option.filter_eq_some_iff.mp (show (s.scopeMap[x]?).filter (·.id == x) = some entry from found)).1
        dsimp only
        split
        · rfl
        · cases owned : entry.occurrence with
          | none => rfl
          | some o =>
            have same : s'.occurrence? o = s.occurrence? o := by
              have := agree _ (.owner above held owned)
              simp only [Cell.Agree] at this
              simp only [State.occurrence?, this]
            simp only [Option.bind_some, same]
            cases stands : s.occurrence? o with
            | none => rfl
            | some owner =>
              have found' : s.occurrenceMap[o]? = some owner := (Option.filter_eq_some_iff.mp (show (s.occurrenceMap[o]?).filter (·.id == o) = some owner from stands)).1
              dsimp only
              rw [keyOf_seen (fun c seen => by cases seen with | scope at_ => exact agree _ (.home above held owned found' at_))
                (agree _ .instanceId)]
  exact walk _ _ rfl (List.suffix_refl _)

/-- The begin: the token taken, the unit entered and the occurrence begun. -/
def openedTask (unit : UnitKey) (flow : FlowId) (element : ElementId) (scope : ScopeOccurrenceId) (sourceType : String) (s : State) :
    State × Occurrence :=
  ({ s.takeToken unit with issuing := unit, issueNext := 0 } : State).beginOccurrence (request element scope flow) .element sourceType

/-- The occurrence the begin makes. -/
abbrev begunTask (unit : UnitKey) (flow : FlowId) (element : ElementId) (scope : ScopeOccurrenceId) : Occurrence :=
  ⟨⟨scope, element, .fresh unit 0⟩, element, scope, .fresh unit 1, .fresh unit 0, .element, .flow, some flow, true⟩

theorem openedTask_eq (unit : UnitKey) (flow : FlowId) (element : ElementId) (scope : ScopeOccurrenceId) (sourceType : String) (s : State) :
    (openedTask unit flow element scope sourceType s).2 = begunTask unit flow element scope := by
  simp [openedTask, beginOccurrence_eq]

/-- What a unit reads of the place it runs in besides its own cells. -/
inductive OpenReads (unit : UnitKey) (base : ScopeOccurrenceId) (s : State) : Cell → Prop where
  | own {c} : Owns unit c → OpenReads unit base s c
  | placed {c} : Placed s base c → OpenReads unit base s c

/-- **A token's begin is local**: it writes only what its unit owns. -/
theorem openedTask_local {Holds : State → Prop} {u : UnitKey} {f : FlowId} {d : ElementId} {σ : ScopeOccurrenceId} {type_ : String} {s : State}
    (absent : s.occurrenceMap[(⟨σ, d, .fresh u 0⟩ : OccurrenceId)]? = none) :
    LocalAt Holds (fun s => .ok (openedTask u f d σ type_ s)) ⟨OpenReads u σ s, Owns u⟩ s := by
  refine LocalAt.step (fun _ owned _ => .own owned) fun s' _ agree => ?_
  have run := agree _ (.own .running)
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  have token := agree _ (.own .taken)
  have report := agree _ (.own .idled)
  have absent' : s'.occurrenceMap[(⟨σ, d, .fresh u 0⟩ : OccurrenceId)]? = none := by
    have := agree (.record ⟨σ, d, .fresh u 0⟩) (.own (.record ⟨0, rfl⟩))
    simp only [Cell.Agree] at this
    exact this.trans absent
  simp only [Cell.Agree] at token report
  have place := instanceOf_seen (base := σ) (fun c seen => by cases seen with | scope at_ => exact agree _ (.placed (.scope at_)))
    (agree _ (.placed .instanceId))
  have parent := parentKey_seen (base := σ) fun c placed => agree c (.placed placed)
  have inst : ∀ t : State, (({ t.takeToken u with issuing := u, issueNext := 0 } : State).instanceOf σ) = t.instanceOf σ :=
    fun t => instanceOf_congr (by simp [takeToken_eq]) (by simp [takeToken_eq]) σ
  have parents : ∀ t : State, (({ t.takeToken u with issuing := u, issueNext := 0 } : State).parentKey σ) = t.parentKey σ :=
    fun t => parentKey_seen fun c placed => by cases placed <;> simp [Cell.Agree, takeToken_eq]
  refine ⟨by rw [openedTask_eq, openedTask_eq], fun c => ?_⟩
  have shape : ∀ t : State, t.occurrenceMap[(⟨σ, d, .fresh u 0⟩ : OccurrenceId)]? = none →
      (openedTask u f d σ type_ t).1 = { ({ t.takeToken u with issuing := u, issueNext := 0 } : State) with
        issued := (t.issued.insert (.fresh u 0) (.occurrence ⟨σ, d⟩)).insert (.fresh u 1) (.activation ⟨t.instanceOf σ, d, .element⟩)
        issueNext := 2, occurrenceMap := t.occurrenceMap.insert ⟨σ, d, .fresh u 0⟩ (begunTask u f d σ)
        busyCount := ({ t.takeToken u with issuing := u, issueNext := 0 } : State).busyPut (begunTask u f d σ)
        idled := idleReport (idleReport t.idled u ((t.queuedTokens[u]?).toList.map (·.busyScope))) u []
        reporting := ({ t.takeToken u with issuing := u, issueNext := 0 } : State).reachReported [] [⟨σ, d, .fresh u 0⟩]
        refs := t.refs.insert ⟨t.instanceOf σ, d, .fresh u 1, .element⟩ ⟨σ, d, .fresh u 0⟩
        draft := { t.draft with started := t.draft.started ++
          [{ occurrence := ⟨t.instanceOf σ, d, .fresh u 1, .element⟩, parent := t.parentKey σ, sourceType := type_ }] } } := by
    intro t none_
    rw [openedTask, beginOccurrence_eq rfl]
    simp only [request, home?_flow, Option.getD_none, keyOf_eq, key, inst, parents, State.refsErase, State.idlePut]
    simp only [takeToken_eq, none_, Option.toList_none, List.flatMap_nil, Nat.zero_add]
  rw [shape s absent, shape s' absent']
  simp only [place, parent, token]
  cases c
  case running =>
    exact .inl ⟨.running, fun _ => by simp [Cell.Agree, runningOf, takeToken_eq, r3, r4, r5, r6, r7]⟩
  case token key =>
    by_cases same : u = key
    · subst same; exact .inl ⟨.taken, fun _ => by simp [Cell.Agree, takeToken_eq]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, takeToken_eq, Std.ExtTreeMap.getElem?_erase, same]
  case record id =>
    by_cases same : (⟨σ, d, .fresh u 0⟩ : OccurrenceId) = id
    · subst same; exact .inl ⟨.record ⟨0, rfl⟩, fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_insert, same]
  case ref key =>
    by_cases same : (⟨s.instanceOf σ, d, .fresh u 1, .element⟩ : OccurrenceKey) = key
    · subst same; exact .inl ⟨.ref ⟨1, rfl⟩, fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_insert, same]
  case issued issue =>
    by_cases one : Issue.fresh u 1 = issue
    · subst one; exact .inl ⟨.issued ⟨1, rfl⟩, fun _ => by simp [Cell.Agree]⟩
    · by_cases two : Issue.fresh u 0 = issue
      · subst two; exact .inl ⟨.issued ⟨0, rfl⟩, fun _ => by simp only [Cell.Agree, Std.ExtTreeMap.getElem?_insert, Std.ReflCmp.compare_self, ite_true]⟩
      · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_insert, one, two]
  case idled key =>
    by_cases same : u = key
    · subst same; exact .inl ⟨.idled, fun _ => idleReport_congr _ report⟩
    · exact .inr ⟨idleReport_other _ _ same, idleReport_other _ _ same⟩
  all_goals exact .inr ⟨by simp [Cell.Agree, takeToken_eq], by simp [Cell.Agree, takeToken_eq]⟩

end Kernel.Proofs.Concurrency.Equal
