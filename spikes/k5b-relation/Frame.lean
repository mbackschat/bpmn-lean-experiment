import Kernel.Laws.Step.Indexed


/-! Scratch (K5b relation spike): the signal-queue frame `Whole`'s preservation needs, derived from the existing
`Framing` contract (`Laws.State.QueuedFrom`) and `Step.conclude`'s batch keys, with no new hook obligation. -/

namespace K5bRel

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Laws.State

/-- A group root's key (DC30), as in `Relation.lean`. -/
def grouped (k : UnitKey) : Bool :=
  match k.path with
  | .finish _ _ :: _ | .ready _ _ :: _ => true
  | _ :: _ => false
  | [] => match k.root with
    | .finish _ _ _ | .ready _ _ _ => true
    | _ => false

theorem finishUnit_grouped {scope : ScopeOccurrenceId} {element : ElementId} {ordinal : Nat} {key : UnitKey}
    (found : UnitKey.finishUnit? scope element ordinal = some key) : grouped key = true := by
  unfold UnitKey.finishUnit? at found
  split at found
  · cases found
  · split at found
    · cases found; simp [grouped]
    · obtain ⟨path, -, rfl⟩ := Option.map_eq_some_iff.mp found
      simp [grouped, UnitKey.ofRoot]

theorem readyUnit_grouped {scope : ScopeOccurrenceId} {trigger : Option OccurrenceId} {ordinal : Nat} {key : UnitKey}
    (found : UnitKey.readyUnit? scope trigger ordinal = some key) : grouped key = true := by
  unfold UnitKey.readyUnit? at found
  split at found
  · split at found
    · cases found; simp [grouped]
    · simp only [Option.bind_eq_bind] at found
      obtain ⟨path, -, found⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨at_, -, found⟩ := Option.bind_eq_some_iff.mp found
      cases found
      simp [grouped, UnitKey.ofRoot]
  · split at found
    · cases found
    · split at found
      · cases found; simp [grouped]
      · obtain ⟨path, -, rfl⟩ := Option.map_eq_some_iff.mp found
        simp [grouped, UnitKey.ofRoot]

variable {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} {base : Program → State → Prop}

/-- **The signal-queue frame of a conclusion**: every signal queued after it was queued when the unit's body began, is
one of the unit's own signals, or is a group root. -/
theorem conclude_signals (framing : Framing hooks hookWrites base) {ctx : Ctx} {unit : UnitKey} {cause : Cause}
    {element : Option ElementId} {owner : ScopeOccurrenceId} {state mid after : State}
    (framedMid : Framed base { state with issuing := unit, issueNext := 0 } ctx.program mid)
    (unrun : state.transitions.contains unit = false)
    (concluded : conclude hooks ctx unit cause element owner mid = .ok after) :
    ∀ key ∈ after.queuedSignals, key ∈ state.queuedSignals ∨ (∃ i, key = unit.signalUnit i) ∨ grouped key = true := by
  obtain ⟨folded, written, groupedKeys, ⟨fold, writing, ⟨roots, -⟩, rfl⟩⟩ := conclude_ok concluded
  obtain ⟨based', ⟨transitions, _⟩, queuedMid, -⟩ := notified_keeps (P := Framed base _ ctx.program)
    (fun _ _ _ kept ran => (framing.contract _).cancelled _ _ _ _ kept ran)
    (fun _ _ _ kept ran => ((framing.contract _).processListen _ _ _ _ _ kept ran).1) framedMid fold
  have fresh : folded.transitions.contains unit = false := by rw [transitions]; exact unrun
  let transition : Transition := folded.draft.transition cause element owner
  have journalledBase := framing.phases.journal _ folded unit transition based' (Laws.State.getElem?_of_contains fresh)
    (Laws.State.transition_started ..) (Laws.State.transition_ended ..)
  obtain ⟨_, -, queuedWritten, -⟩ := framing.written journalledBase writing
  intro key inside
  change key ∈ (written.queueBatch unit groupedKeys).queuedSignals at inside
  rw [Laws.State.queueBatch_grouped_eq] at inside
  rcases (Laws.State.mem_foldl_insert_key (batchKey unit groupedKeys) _ _ _).mp inside with old | ⟨entry, -, same⟩
  · exact .inl (queuedMid.2.1 key (queuedWritten.2.1 key old))
  · cases found : groupedKeys entry.2 with
    | none =>
      rw [batchKey_none found] at same
      exact .inr (.inl ⟨_, same⟩)
    | some root =>
      rw [batchKey_some found] at same
      subst same
      rcases roots _ _ found with ⟨-, _, _, _, rooted⟩ | ⟨_, _, _, -, _, -, rooted⟩
      · exact .inr (.inr (finishUnit_grouped rooted))
      · exact .inr (.inr (readyUnit_grouped rooted))

/-- **The signal-queue frame of a micro-step** whose body keeps every invariant its hooks and phases keep. -/
theorem microStep_signals {inv : Program → State → Prop} (contract : HookContract hooks hookWrites inv)
    (phases : ClosurePhases inv) (pipeline : PipelineKeeps hooks inv) (framing : Framing hooks hookWrites base)
    (based : ∀ program s, inv program s → base program s)
    {ctx : Ctx} {unit : UnitKey} {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId}
    {body : State → Outcome} {state after : State} (holds : inv ctx.program state) (between : Between state)
    (byBody : ∀ {pick : Pick} (keep : Program → State → Prop), HookContract hooks hookWrites keep → BodyPhases keep pick →
      keep ctx.program { state with issuing := unit, issueNext := 0 } →
      ∀ next, body { state with issuing := unit, issueNext := 0 } = .ok next → keep ctx.program next)
    (ran : microStep hooks ctx unit cause element owner body state = .ok after) :
    ∀ key ∈ after.queuedSignals, key ∈ state.queuedSignals ∨ (∃ i, key = unit.signalUnit i) ∨ grouped key = true := by
  obtain ⟨unrun, unseeded, -⟩ := microStep_ok ran
  have entered := phases.enterUnit _ _ _ holds unrun unseeded between
  have framed : Framed base { state with issuing := unit, issueNext := 0 } ctx.program
      { state with issuing := unit, issueNext := 0 } :=
    ⟨framing.phases.enterUnit _ _ _ (based _ _ holds) unrun unseeded between, ⟨rfl, rfl⟩,
      .refl _, .refl _, .refl _⟩
  obtain ⟨mid, ⟨_, framedMid⟩, concluded⟩ := microStep_concludes phases.toBodyPhases pipeline (framing.body _)
    (framing.pipeline _) (fun next ran => ⟨byBody _ contract phases.toBodyPhases entered next ran,
      byBody _ (framing.contract _) (framing.body _) framed next ran⟩) ran
  exact conclude_signals framing framedMid unrun concluded

end K5bRel

#print axioms K5bRel.conclude_signals
#print axioms K5bRel.readyUnit_grouped
