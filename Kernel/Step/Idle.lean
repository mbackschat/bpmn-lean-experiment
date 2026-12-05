module

public import Kernel.Step.Commit

/-! # Step: the closure's idle index

The idle index (`IdleRanked`, DC21, DC29): the place of every idle scope occurrence other than the root, in the order
`Step.idleScope?` picks one in, which `Step.settleIndexed` threads beside the run log and never `State` holds, since the
order it keeps reads the run log (DC4). A closure starts from the places of the scope occurrences its state reports
(`IdleRanked.seeded`), and each micro-step adds those the State layer reported under its unit (`State.idled`), so no
read passes over the scope occurrences; a read skips and drops a place whose scope occurrence is gone, busy or moved. Its coherence is a settle invariant (`Laws.Step.IdleIndexed`). None matches a
guarded type.
-/

public section

namespace Kernel.Step

/-- An idle scope occurrence's place in the order of `Ctx.positionLe` (DC13, DC25): its position's `issueRank` under the
run log, then the position as `tieOrder` orders it (committed first by ordinal, fresh ones by unit, then index), then the
scope occurrence's key, so the order is the one `leastPosition` picks from the scope occurrences in key order. Units of
one rank are compared breadth first under either schedule: under `declarationDepthFirst` the rank is the issuing unit's
run position, so two logged units of one rank are one unit. -/
structure IdlePlace where
  rank : Nat
  tag : Nat
  unit : UnitKey
  number : Nat
  scope : ScopeOccurrenceId

private instance breadthTrans : Std.TransCmp UnitKey.breadth.val := by
  rw [UnitKey.breadth.property]
  exact inferInstanceAs <| Std.TransCmp (compareLex _ _)

/-- The order of places. -/
def idleOrder : IdlePlace → IdlePlace → Ordering :=
  compareLex (compareOn (·.rank)) (compareLex (compareOn (·.tag))
    (compareLex (fun a b => UnitKey.breadth.val a.unit b.unit) (compareLex (compareOn (·.number)) (compareOn (·.scope)))))

instance : Std.TransCmp idleOrder :=
  have : Std.TransCmp fun a b : IdlePlace => UnitKey.breadth.val a.unit b.unit :=
    { eq_swap := fun {a b} => Std.OrientedCmp.eq_swap (cmp := UnitKey.breadth.val) (a := a.unit) (b := b.unit)
      isLE_trans := fun {a b c} => Std.TransCmp.isLE_trans (cmp := UnitKey.breadth.val) (a := a.unit) (b := b.unit)
        (c := c.unit) }
  inferInstanceAs <| Std.TransCmp (compareLex _ _)

/-- A position's place among those of one rank: committed ones first, by ordinal, then fresh ones by unit and index. -/
def idleTie : Issue → Nat × UnitKey × Nat
  | .committed ordinal => (0, .ofRoot .seed, ordinal)
  | .fresh unit index => (1, unit, index)

/-- The place of the scope occurrence `entry` under `schedule` and the run log. -/
def idlePlace (schedule : BranchSchedule) (log : RunLog) (entry : ScopeOccurrence) : IdlePlace :=
  ⟨issueRank schedule log entry.position, (idleTie entry.position).1, (idleTie entry.position).2.1,
    (idleTie entry.position).2.2, entry.id⟩

/-- The idle index (DC21, DC29). -/
structure IdleRanked where
  places : TreeMap IdlePlace Unit idleOrder := ∅

/-- `places` with the place of the scope occurrence keyed `scope` in `state`, when it is one other than the root that
`state` holds idle. -/
def IdleRanked.addPlace (schedule : BranchSchedule) (log : RunLog) (state : State)
    (places : TreeMap IdlePlace Unit idleOrder) (scope : ScopeOccurrenceId) :
    TreeMap IdlePlace Unit idleOrder :=
  match state.scopeMap[scope]? with
  | some entry => if entry.id != State.root && state.idle entry.id then places.insert (idlePlace schedule log entry) () else places
  | none => places

/-- The index once the unit `unit` ran and `log` recorded it: the places of the scope occurrences reported under `unit`
that `after` holds idle. Every writer of the micro-step reports under it, the token it took included
(`State.takeToken`). -/
def IdleRanked.reported (schedule : BranchSchedule) (idle : IdleRanked) (log : RunLog) (unit : UnitKey) (after : State) :
    IdleRanked :=
  ⟨(after.idled.getD unit ∅).foldl (fun places scope _ => IdleRanked.addPlace schedule log after places scope) idle.places⟩

/-- The index a closure starts from, under `log`: the places of the scope occurrences `state` reports under any unit
that it holds idle, which are the committed state's idle ones (the seed unit's reports, `Step.orderJournal`) and those
the input's first unit reported, so no pass over the scope occurrences (`Laws.Step.seeded_covers`). -/
def IdleRanked.seeded (schedule : BranchSchedule) (log : RunLog) (state : State) : IdleRanked :=
  ⟨(idleReportedScopes state.idled).foldl (IdleRanked.addPlace schedule log state) ∅⟩

/-- The least place of `places` whose scope occurrence `state` holds idle, other than the root and at that place, that
`accept` takes; the places before it of scope occurrences gone, busy or moved dropped, those `accept` refuses kept
(`skipped`); `fuel`, the places' size, bounds the reads. -/
def IdleRanked.seek (schedule : BranchSchedule) (log : RunLog) (state : State) (accept : ScopeOccurrence → Bool) :
    Nat → TreeMap IdlePlace Unit idleOrder → List IdlePlace →
      Option ScopeOccurrence × TreeMap IdlePlace Unit idleOrder
  | 0, places, skipped => (none, skipped.foldl (fun places place => places.insert place ()) places)
  | fuel + 1, places, skipped =>
    match places.minKey? with
    | none => (none, skipped.foldl (fun places place => places.insert place ()) places)
    | some place =>
      match state.scopeMap[place.scope]? with
      | some entry =>
        if entry.id != State.root && state.idle entry.id && idleOrder place (idlePlace schedule log entry) == .eq then
          if accept entry then (some entry, skipped.foldl (fun places place => places.insert place ()) places)
          else IdleRanked.seek schedule log state accept fuel (places.erase place) (place :: skipped)
        else IdleRanked.seek schedule log state accept fuel (places.erase place) skipped
      | none => IdleRanked.seek schedule log state accept fuel (places.erase place) skipped

/-- The idle scope occurrence the index places first among those `accept` takes, and the index without the places it
dropped. -/
def IdleRanked.pick (schedule : BranchSchedule) (idle : IdleRanked) (log : RunLog) (state : State)
    (accept : ScopeOccurrence → Bool) : Option ScopeOccurrence × IdleRanked :=
  let (found, places) := IdleRanked.seek schedule log state accept idle.places.size idle.places []
  (found, ⟨places⟩)

end Kernel.Step
