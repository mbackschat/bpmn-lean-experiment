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

/-- The idle reports' shape (`State.idled`): under each issuer (`State.issuing`), the scope occurrences a writer
unmarked or entered while it issued. Keyed by the issuer, not by when, so two units' reports land alike in either
order (`Laws.Step.scope_entries_commute`). -/
abbrev IdleReports := TreeMap UnitKey (TreeMap ScopeOccurrenceId Unit compare) compare

/-- `reports` with `scopes` added under `issuer`, unchanged when `scopes` is empty. -/
def idleInsert (reports : IdleReports) (issuer : UnitKey) (scopes : List ScopeOccurrenceId) : IdleReports :=
  if scopes.isEmpty then reports
  else reports.insert issuer (scopes.foldl (fun set scope => set.insert scope ()) (reports.getD issuer ∅))

/-- `reports` with `scopes` other than the root (`State.root`) reported under `issuer`. The root is never indexed
(`Step.idleScope?` skips it), and a closure that moves tokens in the root unmarks it at almost every writer, so
reporting it would insert into the per-issuer map several times a micro-step (K13e, 2026-11-29: the loop witness
1.18× slower than without the reports, 1.07× once the root is skipped, as without them). -/
def idleReport (reports : IdleReports) (issuer : UnitKey) (scopes : List ScopeOccurrenceId) : IdleReports :=
  idleInsert reports issuer (scopes.filter (· != ScopeOccurrenceId.ofSegments []))

/-- The scope occurrence an open item keeps busy, none for a passive one (`State.busyScopes`). -/
def OpenItem.busy (item : OpenItem) : List ScopeOccurrenceId := if item.passive then [] else [item.scope]

/-- The scope occurrence an occurrence keeps busy once begun (`State.busyScopes`). -/
def Occurrence.busy (occurrence : Occurrence) : List ScopeOccurrenceId := if occurrence.begun then [occurrence.scope] else []

end Kernel
