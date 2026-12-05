module

public import Kernel.State.Map

/-! # State: a map moved at its touched entries (DC12, DC21)

The lookups the commit's renaming (`Kernel.State.Rename`) moves each family with: the entries a commit may move, read
from the smaller of a map and the keys the closure touched, and the map with those entries replaced, beside the full
move the renaming specifies. Its TypeScript pair is `state/touched.ts`.
-/

public section

namespace Kernel

section Touched

variable {κ ν : Type} [Ord κ] [Std.TransOrd κ]

/-- The entries of `m` under the keys `touched`, each looked up once, in the order of `touched`. -/
def foundEntries (touched : List κ) (m : TreeMap κ ν compare) : List (κ × ν) :=
  touched.filterMap fun k => (m[k]?).map (k, ·)

/-- The entries of `m` the commit may move, from the smaller source: when `m` holds at most `bound` entries, its entries
whose key `moves`, in one walk, else the keys `touched ()` names, each looked up, built only then, so a commit pays for
the fewer of its entries and its keys (`bound`, how many keys `touched ()` lists). Each source holds every entry a moving
key names wherever `touched ()` lists every such key (`Laws.State.Keyed.TouchedCovers`). -/
def touchedFound (moves : κ → Bool) (bound : Nat) (touched : Unit → List κ) (m : TreeMap κ ν compare) :
    List (κ × ν) :=
  if m.size ≤ bound then m.toList.filter (moves ·.1) else foundEntries (touched ()) m

/-- `m` with every entry moved by `move`, inserted into an empty map in `m`'s key order. -/
def moveAll (move : κ → ν → κ × ν) (m : TreeMap κ ν compare) : TreeMap κ ν compare :=
  m.foldl (fun acc k v => acc.insert (move k v).1 (move k v).2) ∅

/-- `m` with its entries `found` replaced by `moved`: their keys erased, then each moved entry inserted, every other
entry kept, so a commit pays for the entries it touched, not for the map. It is the full move (`moveAll`) wherever
`moved` is `found` moved, which are the entries of the keys that move, and the move fixes every other entry and keeps
the entries' keys apart (`Laws.State.Keyed.MovedAt.moveFound_eq`). -/
def moveFound (found moved : List (κ × ν)) (m : TreeMap κ ν compare) : TreeMap κ ν compare :=
  moved.foldl (fun map entry => map.insert entry.1 entry.2) (found.foldl (fun kept entry => kept.erase entry.1) m)

end Touched


end Kernel
