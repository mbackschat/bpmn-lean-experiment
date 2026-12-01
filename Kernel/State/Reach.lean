module

public import Kernel.State.Key
public import Kernel.State.Map

/-! # The reach indexes' shape

How a reach index (DC21) moves: one count per position an Inclusive join's reach starts from, under its scope occurrence
and its key (`ReachKey`), so a join reads a scope occurrence's distinct keys (`Feature.Flow.positions`) instead of a pass
over the tokens, items, scope occurrences and slots. `State.reachIn` counts the positions of the state's entries
(`State.reachEntries`), each family's beside its type (`Token.flowReach`, `OpenItem.elementReach`, `ScopeOccurrence.elementReach`,
`Parked.reach`, `Held.reach`), and `Compensations.resumes` those of the compensation runs' resumes (`RunRecord.reach`).
Its TypeScript pair is `state/reach.ts`.
-/

@[expose] public section

namespace Kernel

/-- A position key of the reach index (`State.reachIn`): the flow a token, or a compensation run's resume that leaves
on selected flows, continues on; the element a non-passive open item, a child scope occurrence, a held occurrence or a
resume that leaves by its outgoing flows continues from; or the flow of a parked arrival, which continues from the
flow's target unless that is the join reading it (`Feature.Flow.reachFlows`). -/
inductive ReachKey where
  | flow (sequenceFlow : FlowId)
  | element (id : ElementId)
  | parked (sequenceFlow : FlowId)
  deriving DecidableEq

/-- The tag and identifier a key compares by: by kind, then by identifier. -/
def ReachKey.sortKey : ReachKey → Nat × String
  | .flow sequenceFlow => (0, sequenceFlow.value)
  | .element id => (1, id.value)
  | .parked sequenceFlow => (2, sequenceFlow.value)

instance : Ord ReachKey where
  compare := compareLex (compareOn fun key : ReachKey => key.sortKey.1) (compareOn fun key : ReachKey => key.sortKey.2)

instance : Std.TransOrd ReachKey := inferInstanceAs <| Std.TransCmp (compareLex _ _)

instance : Std.LawfulEqOrd ReachKey where
  eq_of_compare {a b} h := by
    have h : compareLex (compareOn fun key : ReachKey => key.sortKey.1) (compareOn fun key : ReachKey => key.sortKey.2) a b = .eq := h
    rw [compareLex_eq_eq] at h
    have tags : a.sortKey.1 = b.sortKey.1 := Std.LawfulEqOrd.eq_of_compare h.1
    have names : a.sortKey.2 = b.sortKey.2 := Std.LawfulEqOrd.eq_of_compare h.2
    clear h
    match a, b, tags, names with
    | .flow ⟨_⟩, .flow ⟨_⟩, _, names | .element ⟨_⟩, .element ⟨_⟩, _, names | .parked ⟨_⟩, .parked ⟨_⟩, _, names =>
      simp only [ReachKey.sortKey] at names
      rw [names]
    | .flow _, .element _, tags, _ | .flow _, .parked _, tags, _ | .element _, .flow _, tags, _
    | .element _, .parked _, tags, _ | .parked _, .flow _, tags, _ | .parked _, .element _, tags, _ =>
      simp [ReachKey.sortKey] at tags

/-- The reach index's shape (`State.reachIn`, DC21): under each scope occurrence, how many of its positions an
Inclusive join's reach starts from (`Feature.Flow.positions`) hold each key. No entry for a count of zero, no scope
occurrence with none (`Laws.State.ReachCounted`). -/
abbrev ReachIndex := TreeMap ScopeOccurrenceId (TreeMap ReachKey Nat compare) compare

/-- `index` with one more count of each entry. -/
def reachMark (index : ReachIndex) (entries : List (ScopeOccurrenceId × ReachKey)) : ReachIndex :=
  entries.foldl (fun index (scope, key) =>
    let inner := index.getD scope ∅
    index.insert scope (inner.insert key (inner.getD key 0 + 1))) index

/-- `index` with one count fewer of each entry, a count reaching zero erased and a scope occurrence left with none
erased. -/
def reachUnmark (index : ReachIndex) (entries : List (ScopeOccurrenceId × ReachKey)) : ReachIndex :=
  entries.foldl (fun index (scope, key) =>
    let inner := index.getD scope ∅
    let n := inner.getD key 0
    let rest := if n ≤ 1 then inner.erase key else inner.insert key (n - 1)
    if rest.isEmpty then index.erase scope else index.insert scope rest) index
end Kernel
