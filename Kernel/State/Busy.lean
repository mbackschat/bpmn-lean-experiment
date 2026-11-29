module

public import Kernel.State.Map
public import Kernel.State.Items
public import Kernel.State.Occurrence

/-! # The busy index's counting

How `State.busyCount` (DC21, DC29) moves: one mark per entry that keeps a scope occurrence busy, one fewer per entry
that stops keeping it, and which scope occurrence an open item or an occurrence keeps busy. Its TypeScript pair is
`state/busy.ts`.
-/

@[expose] public section

namespace Kernel

/-- `count` with one more busy mark on each of `scopes`, repeats counted (`State.busyCount`). -/
def busyMark (count : TreeMap ScopeOccurrenceId Nat compare) (scopes : List ScopeOccurrenceId) :
    TreeMap ScopeOccurrenceId Nat compare :=
  scopes.foldl (fun count scope => count.insert scope (count.getD scope 0 + 1)) count

/-- `count` with one busy mark fewer on each of `scopes`, a count reaching zero erased (`State.busyCount`). -/
def busyUnmark (count : TreeMap ScopeOccurrenceId Nat compare) (scopes : List ScopeOccurrenceId) :
    TreeMap ScopeOccurrenceId Nat compare :=
  scopes.foldl (fun count scope =>
    let n := count.getD scope 0
    if n ≤ 1 then count.erase scope else count.insert scope (n - 1)) count

/-- The scope occurrence an open item keeps busy, none for a passive one (`State.busyScopes`). -/
def OpenItem.busy (item : OpenItem) : List ScopeOccurrenceId := if item.passive then [] else [item.scope]

/-- The scope occurrence an occurrence keeps busy once begun (`State.busyScopes`). -/
def Occurrence.busy (occurrence : Occurrence) : List ScopeOccurrenceId := if occurrence.begun then [occurrence.scope] else []

end Kernel
