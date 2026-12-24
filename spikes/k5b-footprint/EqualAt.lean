module

public import EqualWrite
import all Kernel.State

/-! # Spike: a run's locality stage by stage, and the cells a unit owns

`LocalAt.bind` composes the stages of one run from the one state it starts in, so a unit's footprint is the union of its
stages' at the states they ran in. `Owns unit` are the cells keyed under `unit` itself, which no other unit touches; what
is left of a footprint is what units may share. Neither names a feature. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step

/-! ## Composition from one state -/

/-- What one stage and then the next read and write. A scan the first wrote still counts as read when the next reads it. -/
def Footprint.seq (F G : Footprint) : Footprint where
  reads c := F.reads c ∨ (¬ F.writes c ∨ c.Scan) ∧ G.reads c
  writes c := F.writes c ∨ G.writes c

theorem LocalAt.bind {α β : Type} {Holds Then : State → Prop} {f : State → Except Failure (State × α)}
    {g : α → State → Except Failure (State × β)} {F G : Footprint} {s : State} (localF : LocalAt Holds f F s)
    (holds : Holds s) (localG : ∀ t a, f s = .ok (t, a) → LocalAt Then (g a) G t)
    (keeps : ∀ s' t a, Holds s' → (∀ c, F.reads c → c.Agree s s') → f s' = .ok (t, a) → Then t) :
    LocalAt Holds (andThen f g) (F.seq G) s := by
  intro s' atS' agree u b ran
  unfold andThen at ran ⊢
  cases ranF : f s with
  | error e => rw [ranF] at ran; cases ran
  | ok made =>
    obtain ⟨t, a⟩ := made
    rw [ranF] at ran
    have agreeF : ∀ c, F.reads c → c.Agree s s' := fun c reads => agree c (.inl reads)
    obtain ⟨t', ranF', cells⟩ := localF s' atS' agreeF t a ranF
    have carried : ∀ c, (¬ F.writes c ∨ c.Scan → c.Agree s s') → c.Agree t t' := fun c before => by
      by_cases written : F.writes c
      · exact (cells c).1 written fun scan => before (.inr scan)
      · have kept := (cells c).2 written
        exact kept.1.symm.trans ((before (.inl written)).trans kept.2)
    obtain ⟨u', ran', cells'⟩ := localG t a ranF t' (keeps s' t' a atS' agreeF ranF')
      (fun c reads => carried c fun open_ => agree c (.inr ⟨open_, reads⟩)) u b ran
    refine ⟨u', by rw [ranF']; exact ran', fun c => ⟨fun written before => ?_, fun unwritten => ?_⟩⟩
    · by_cases byG : G.writes c
      · exact (cells' c).1 byG fun scan => carried c fun _ => before scan
      · have kept := (cells' c).2 byG
        exact kept.1.symm.trans (((cells c).1 (written.resolve_right byG) before).trans kept.2)
    · have one := (cells c).2 fun h => unwritten (.inl h)
      have two := (cells' c).2 fun h => unwritten (.inr h)
      exact ⟨one.1.trans two.1, one.2.trans two.2⟩

theorem LocalAt.widen {α : Type} {Holds : State → Prop} {f : State → Except Failure (State × α)} {F G : Footprint} {s : State}
    (localF : LocalAt Holds f F s) (reads : ∀ c, F.reads c → G.reads c) (writes : ∀ c, F.writes c → G.writes c)
    (covered : ∀ c, G.writes c → ¬ c.Scan → F.writes c ∨ G.reads c) : LocalAt Holds f G s := by
  intro s' atS' agree t a ran
  obtain ⟨t', ran', cells⟩ := localF s' atS' (fun c inside => agree c (reads c inside)) t a ran
  refine ⟨t', ran', fun c => ⟨fun written before => ?_, fun unwritten => (cells c).2 fun h => unwritten (writes c h)⟩⟩
  by_cases byF : F.writes c
  · exact (cells c).1 byF before
  · have kept := (cells c).2 byF
    refine kept.1.symm.trans (Cell.Agree.trans ?_ kept.2)
    by_cases scan : c.Scan
    · exact before scan
    · exact agree c ((covered c written scan).resolve_left byF)

/-- Stages local at one footprint compose at it. -/
theorem LocalAt.next {α β : Type} {Holds Then : State → Prop} {f : State → Except Failure (State × α)}
    {g : α → State → Except Failure (State × β)} {F : Footprint} {s : State} (covers : ∀ c, F.writes c → ¬ c.Scan → F.reads c)
    (localF : LocalAt Holds f F s) (holds : Holds s) (localG : ∀ t a, f s = .ok (t, a) → LocalAt Then (g a) F t)
    (keeps : ∀ s' t a, Holds s' → (∀ c, F.reads c → c.Agree s s') → f s' = .ok (t, a) → Then t) : LocalAt Holds (andThen f g) F s :=
  (localF.bind holds localG keeps).widen (fun _ reads => reads.elim id And.right) (fun _ writes => writes.elim id id)
    fun c written keyed => .inr (covers c written keyed)

theorem LocalAt.weaken {α : Type} {Holds Fewer : State → Prop} {f : State → Except Failure (State × α)} {F : Footprint} {s : State}
    (localF : LocalAt Holds f F s) (implies : ∀ s, Fewer s → Holds s) : LocalAt Fewer f F s :=
  fun s' atS' => localF s' (implies s' atS')

/-- A step is local where one it equals on the states agreeing on its reads is. -/
theorem LocalAt.congr {α : Type} {Holds : State → Prop} {f g : State → Except Failure (State × α)} {F : Footprint} {s : State}
    (localF : LocalAt Holds f F s) (holds : Holds s) (same : ∀ s', Holds s' → (∀ c, F.reads c → c.Agree s s') → g s' = f s') :
    LocalAt Holds g F s := by
  intro s' atS' agree t a ran
  rw [same s holds fun c _ => .refl c s] at ran
  rw [same s' atS' agree]
  exact localF s' atS' agree t a ran

/-- A step that is `f` up to where its failures are located (`Step.microStep`): a located failure is still a failure, and
`LocalAt` constrains successes alone. -/
theorem LocalAt.located {α : Type} {Holds : State → Prop} {f g : State → Except Failure (State × α)} {F : Footprint} {s : State}
    (localF : LocalAt Holds f F s) (holds : Holds s)
    (same : ∀ s', Holds s' → (∀ c, F.reads c → c.Agree s s') → ∃ h, g s' = (f s').mapError h) : LocalAt Holds g F s := by
  intro s' atS' agree t a ran
  obtain ⟨h, here⟩ := same s holds fun c _ => .refl c s
  obtain ⟨h', there⟩ := same s' atS' agree
  rw [here] at ran
  cases ranF : f s with
  | error e => rw [ranF] at ran; cases ran
  | ok v =>
    rw [ranF] at ran
    cases ran
    obtain ⟨t', ran', cells⟩ := localF s' atS' agree t a ranF
    exact ⟨t', by rw [there, ran']; rfl, cells⟩

/-- A step that only reads. -/
theorem LocalAt.read {α : Type} {Holds : State → Prop} {r : State → Except Failure α} {reads : Cell → Prop} {s : State}
    (determined : ∀ s', Holds s' → (∀ c, reads c → c.Agree s s') → r s' = r s) :
    LocalAt Holds (fun s => (r s).map (s, ·)) ⟨reads, fun _ => False⟩ s := by
  intro s' atS' agree t a ran
  dsimp only at ran ⊢
  rw [determined s' atS' agree]
  cases made : r s with
  | error e => rw [made] at ran; cases ran
  | ok b =>
    rw [made] at ran
    cases ran
    exact ⟨s', rfl, fun c => ⟨False.elim, fun _ => ⟨.refl c _, .refl c _⟩⟩⟩

/-- A step that never fails. -/
theorem LocalAt.write {α : Type} {Holds : State → Prop} {w : State → State × α} {F : Footprint} {s : State}
    (cells : ∀ s', Holds s' → (∀ c, F.reads c → c.Agree s s') → (w s').2 = (w s).2 ∧
      ∀ c : Cell, (F.writes c → (c.Scan → c.Agree s s') → c.Agree (w s).1 (w s').1) ∧ (¬ F.writes c → c.Agree s (w s).1 ∧ c.Agree s' (w s').1)) :
    LocalAt Holds (fun s => .ok (w s)) F s := fun s' atS' agree t a ran => by
  have made := Except.ok.inj ran
  obtain ⟨rfl, rfl⟩ : (w s).1 = t ∧ (w s).2 = a := ⟨congrArg Prod.fst made, congrArg Prod.snd made⟩
  exact ⟨(w s').1, by rw [← (cells s' atS' agree).1], (cells s' atS' agree).2⟩

/-! ## What a unit owns -/

/-- `issue` is one of `unit`'s. -/
def Of (unit : UnitKey) (issue : Issue) : Prop := ∃ index, issue = .fresh unit index

/-- The cells keyed under `unit`: its queue entries, its transition and reports, its batches' keys and whatever carries an
issue it made. No other unit writes or reads one (`owns_apart`). -/
inductive Owns (unit : UnitKey) : Cell → Prop where
  | running : Owns unit .running
  | taken : Owns unit (.token unit)
  | taking : Owns unit (.signal unit)
  | transition : Owns unit (.transition unit)
  | idled : Owns unit (.idled unit)
  | reported : Owns unit (.parkedBy unit)
  | outbox : Owns unit (.outbox unit)
  | token (index) : Owns unit (.token (unit.tokenUnit index))
  | signal (index) : Owns unit (.signal (unit.signalUnit index))
  | issued {issue} : Of unit issue → Owns unit (.issued issue)
  | record {id} : Of unit id.ordinal → Owns unit (.record id)
  | itemOrdinal {id} : Of unit id.ordinal → Owns unit (.itemOrdinal id)
  | held {id} : Of unit id.ordinal → Owns unit (.held id)
  /-- Its own occurrence's arrival, parked at a join. -/
  | parked {id} : Of unit id.ordinal → Owns unit (.parked id)
  /-- Whether its own occurrence's end listeners raised, which its record's removal erases (`State.withoutRecord`). -/
  | endRaised {id} : Of unit id.ordinal → Owns unit (.endRaised id)
  | owners {id} : Of unit id.ordinal → Owns unit (.owners id)
  | attached {id} : Of unit id.ordinal → Owns unit (.attached id)
  | ref {key} : Of unit key.activation → Owns unit (.ref key)
  | item {key} : Of unit key.ordinal → Owns unit (.item key)
  | scope {parent : ScopeOccurrenceId} {element issue} : Of unit issue → Owns unit (.scope (parent.child element issue))
  | binding {parent : ScopeOccurrenceId} {element issue} (name) : Of unit issue → Owns unit (.binding (parent.child element issue) name)
  | bound {parent : ScopeOccurrenceId} {element issue} : Of unit issue → Owns unit (.bound (parent.child element issue))
  /-- Whether an interrupting start ended the work there. -/
  | interrupted {parent : ScopeOccurrenceId} {element issue} : Of unit issue → Owns unit (.interrupted (parent.child element issue))
  /-- The instance data of a scope occurrence it entered, none but where that is a called instance's root. -/
  | calls {parent : ScopeOccurrenceId} {element issue} : Of unit issue → Owns unit (.calls (parent.child element issue))
  /-- A completed occurrence's compensation record, under the position its completion issued (`Hooks.completed`). -/
  | retained {issue} : Of unit issue → Owns unit (.retained issue)
  | touchedRecord {issue} : Of unit issue → Owns unit (.touchedRecord issue)
  /-- The loop's record of a body it began, and which item runs in a scope occurrence it entered. -/
  | body {id} : Of unit id.ordinal → Owns unit (.body id)
  | touchedBody {id} : Of unit id.ordinal → Owns unit (.touchedBody id)
  | seat {body} {parent : ScopeOccurrenceId} {element issue} : Of unit issue → Owns unit (.seat body (parent.child element issue))

/-- Neither unit's batch queued the other. -/
def Unrelated (u v : UnitKey) : Prop :=
  u ≠ v ∧ ∀ index, u ≠ v.tokenUnit index ∧ u ≠ v.signalUnit index ∧ v ≠ u.tokenUnit index ∧ v ≠ u.signalUnit index

theorem Of.apart {u v : UnitKey} {issue : Issue} (one : Of u issue) (two : Of v issue) : u = v := by
  obtain ⟨i, rfl⟩ := one; obtain ⟨j, same⟩ := two; exact (Issue.fresh.inj same).1

theorem child_inj {a b : ScopeOccurrenceId} {d e : ElementId} {i j : Issue} (same : a.child d i = b.child e j) : i = j := by
  have := congrArg ScopeOccurrenceId.segments same
  simp only [ScopeOccurrenceId.child_segments, List.cons.injEq, ScopeSegment.mk.injEq] at this
  exact this.1.2

/-- **Two units own no cell in common** but the running micro-step's own parts. -/
theorem owns_apart {u v : UnitKey} (apart : Unrelated u v) {c : Cell} (one : Owns u c) (two : Owns v c) : c = .running := by
  obtain ⟨distinct, apart⟩ := apart
  generalize same : c = c' at two
  cases one <;> cases two <;> try (first | rfl | (cases same; done))
  case token.token i j =>
    have := Cell.token.inj same
    exact absurd (by simpa using congrArg UnitKey.parent? this) (fun h : (u = v ∧ i = j) => distinct h.1)
  case signal.signal i j =>
    have := Cell.signal.inj same
    exact absurd (by simpa using congrArg UnitKey.parent? this) (fun h : (u = v ∧ i = j) => distinct h.1)
  case scope.scope one _ _ _ two => exact absurd (one.apart (child_inj (Cell.scope.inj same) ▸ two)) distinct
  case binding.binding one _ _ _ _ two => exact absurd (one.apart (child_inj (Cell.binding.inj same).1 ▸ two)) distinct
  case bound.bound one _ _ _ two => exact absurd (one.apart (child_inj (Cell.bound.inj same) ▸ two)) distinct
  case interrupted.interrupted one _ _ _ two => exact absurd (one.apart (child_inj (Cell.interrupted.inj same) ▸ two)) distinct
  case calls.calls one _ _ _ two => exact absurd (one.apart (child_inj (Cell.calls.inj same) ▸ two)) distinct
  case seat.seat one _ _ _ _ two => exact absurd (one.apart (child_inj (Cell.seat.inj same).2 ▸ two)) distinct
  all_goals
    cases same
    first
      | exact absurd rfl distinct
      | exact absurd rfl (apart _).1
      | exact absurd rfl (apart _).2.1
      | exact absurd rfl (apart _).2.2.1
      | exact absurd rfl (apart _).2.2.2
      | exact absurd (Of.apart ‹_› ‹_›) distinct

/-! ## What a unit that has not run cannot be read by -/

/-- `unit` has issued nothing. -/
def Untabled (unit : UnitKey) (s : State) : Prop := ∀ index, s.issued[Issue.fresh unit index]? = none

theorem untabled_of {program : Program} {s : State} (formed : WellFormed program s) (idle : s.issuing = .ofRoot .seed)
    {unit : UnitKey} (fresh : s.transitions.contains unit = false) (unseeded : unit ≠ .ofRoot .seed) : Untabled unit s := by
  intro index
  cases found : s.issued[Issue.fresh unit index]? with
  | none => rfl
  | some slot =>
    rcases formed.issuer.ran unit index _ found with ran | same
    · rw [fresh] at ran; cases ran
    · exact absurd (same.trans idle) unseeded

/-- A scope occurrence at or above a standing one carries no issue of a unit that issued nothing. -/
theorem above_untabled {program : Program} {s : State} (formed : WellFormed program s) {unit : UnitKey} (untabled : Untabled unit s)
    {base : ScopeOccurrenceId} (stands : base ∈ s.scopeMap) {parent : ScopeOccurrenceId} {element : ElementId} {issue : Issue}
    (above : Above base (parent.child element issue)) : ¬ Of unit issue := by
  rintro ⟨index, rfl⟩
  obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp stands)
  have member : entry ∈ s.scopes := by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, found⟩
  obtain ⟨H, history, own⟩ := formed.issued.scopes entry member
  rw [formed.distinct.scopesKeyed _ _ found] at own
  have climb : ∀ (front rest : List ScopeSegment), H (.ofSegments (front ++ rest)) → H (.ofSegments rest) := by
    intro front rest
    induction front with
    | nil => exact id
    | cons segment front ih => exact fun h => ih (history.closed _ _ h)
  obtain ⟨front, joined⟩ := above
  have here := climb front _ (by rw [joined, ScopeOccurrenceId.ofSegments_eta]; exact own)
  rw [ScopeOccurrenceId.child_segments] at here
  have := history.tabled _ _ unit index here rfl
  rw [untabled index] at this
  cases this

/-- No scope occurrence that was issued is one of a unit that issued nothing. -/
theorem scope_untabled {s : State} {unit : UnitKey} (untabled : Untabled unit s) {parent : ScopeOccurrenceId} {element : ElementId} {issue : Issue}
    (issued : ScopeIssued s (parent.child element issue)) : ¬ Of unit issue := by
  rintro ⟨index, rfl⟩
  obtain ⟨H, history, own⟩ := issued
  rw [← ScopeOccurrenceId.ofSegments_eta (parent.child element _), ScopeOccurrenceId.child_segments] at own
  have := history.tabled _ _ unit index own rfl
  rw [untabled index] at this
  cases this

theorem record_untabled {program : Program} {s : State} (formed : WellFormed program s) {unit : UnitKey} (untabled : Untabled unit s)
    {id : OccurrenceId} {occurrence : Occurrence} (found : s.occurrenceMap[id]? = some occurrence) : ¬ Of unit id.ordinal := by
  rintro ⟨index, same⟩
  have keyed := formed.distinct.occurrencesKeyed _ _ found
  have := (formed.issued.occurrences occurrence (mem_occurrenceList.mpr ⟨_, found⟩)).2.2.2 unit index (by rw [keyed]; exact same)
  rw [untabled index] at this
  cases this

theorem absent_record {program : Program} {s : State} (formed : WellFormed program s) {unit : UnitKey} (untabled : Untabled unit s)
    {id : OccurrenceId} (own : Of unit id.ordinal) : s.occurrenceMap[id]? = none := by
  cases found : s.occurrenceMap[id]? with
  | none => rfl
  | some occurrence => exact absurd own (record_untabled formed untabled found)

end Kernel.Proofs.Concurrency.Equal
