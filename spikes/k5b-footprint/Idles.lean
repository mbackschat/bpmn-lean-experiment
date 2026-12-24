module

public import EqualEffect
import all Kernel.State
import all Kernel.State.Slots

/-! # Spike (K5b Q3, second half): what the idle gate needs of a unit beside an idle check

`Idle.IdleCovers` asks of every unit that it makes no standing idle scope occurrence busy without a place of its work there (`busy`), and
that whatever scope occurrence it ends it removes (`stays`). As hook facts both are false: a unit enters scope occurrences of its own and
fills them, and an instance's completion ends its scope occurrence with no removal (external review, 2026-12-24).

Neither is needed. That the other unit ends or changes no scope occurrence the idle check reads is `told_apart`'s, whose cells hold the scope
occurrence (`.scope`). That it puts no work there follows from the other order: run after the idle check, which ended the scope
occurrence, the unit writes the same cells, so the work would lie in a scope occurrence that no longer stands, and every reached state is
well formed. `idle_after` says so of any three states. It asks nothing of a hook. -/

@[expose] public section

namespace K5bIdles

open Kernel Kernel.Laws.State Kernel.Proofs.Concurrency.Equal

variable {program : Program} {s t u : State}

/-- **What one unit writes in both orders leaves idle what the other ended.** `t` is `s` after the unit; `u` is reached by the same unit
after another ended `x`, so it holds at every cell the unit changed what `t` holds (`written`). -/
theorem idle_after {x : ScopeOccurrenceId} (formed : WellFormed program u) (gone : x ∉ scopeIds u) (idle : x ∉ s.busyScopes) (drained : t.batchTokens = [])
    (written : ∀ c : Cell, ¬ c.Scan → ¬ c.Agree s t → c.Agree t u) : x ∉ t.busyScopes := by
  have same : ∀ c : Cell, ¬ c.Scan → c.Agree s t ∨ c.Agree t u := fun c keyed => (Classical.em (c.Agree s t)).imp id (written c keyed)
  intro busy
  simp only [State.busyScopes, List.mem_append, List.mem_map, List.mem_filter, List.mem_filterMap, FeatureSlots.keptAlive, State.allTokens, drained, List.append_nil, not_or] at busy idle
  obtain ⟨⟨⟨⟨tokens, items⟩, records⟩, children⟩, parked, held⟩ := idle
  rcases busy with (((token | item) | record) | child) | parks | holds
  · obtain ⟨_, ⟨⟨key, token⟩, inside, rfl⟩, rfl⟩ := token
    have found := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp inside
    rcases same (.token key) (fun h => h) with old | new
    · exact tokens ⟨token, .inl ⟨(key, token), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr (Eq.trans (Eq.symm old) found), rfl⟩, rfl⟩
    · refine gone (formed.owned.tokenScopes token ?_)
      rw [← allTokens_eq]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨(key, token), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr (Eq.trans new found), rfl⟩)
  · obtain ⟨item, ⟨inside, keeps⟩, rfl⟩ := item
    obtain ⟨key, found⟩ := mem_itemList.mp inside
    rcases same (.item key) (fun h => h) with old | new
    · exact items ⟨item, ⟨mem_itemList.mpr ⟨key, Eq.trans (Eq.symm old) found⟩, keeps⟩, rfl⟩
    · exact gone (formed.owned.itemScopes item (mem_itemList.mpr ⟨key, Eq.trans new found⟩))
  · obtain ⟨occurrence, ⟨inside, begun⟩, rfl⟩ := record
    obtain ⟨id, found⟩ := mem_occurrenceList.mp inside
    rcases same (.record id) (fun h => h) with old | new
    · exact records ⟨occurrence, ⟨mem_occurrenceList.mpr ⟨id, Eq.trans (Eq.symm old) found⟩, begun⟩, rfl⟩
    · exact gone (formed.owned.occurrenceScopes occurrence (mem_occurrenceList.mpr ⟨id, Eq.trans new found⟩))
  · obtain ⟨entry, inside, parent⟩ := child
    rw [scopes_eq] at inside children
    obtain ⟨y, found⟩ := mem_scopeList.mp inside
    rcases same (.scope y) (fun h => h) with old | new
    · exact children ⟨entry, mem_scopeList.mpr ⟨y, Eq.trans (Eq.symm old) found⟩, parent⟩
    · have member : entry ∈ u.scopes := by rw [scopes_eq]; exact mem_scopeList.mpr ⟨y, Eq.trans new found⟩
      obtain ⟨root, top, chain⟩ := formed.rooted
      obtain ⟨entry', member', same', parent', named, onward⟩ := (chain entry member).step fun is => by rw [(top entry member).mpr is] at parent; cases parent
      obtain rfl : entry' = entry := scope_unique formed.distinct member' member same'
      rw [named] at parent; cases parent
      exact gone (onward.present root)
  · obtain ⟨waiting, inside, rfl⟩ := parks
    have found := mem_parkedList.mp inside
    rcases same (.parked waiting.occurrence) (fun h => h) with old | new
    · exact parked ⟨waiting, mem_parkedList.mpr (Eq.trans (Eq.symm old) found), rfl⟩
    · exact gone (formed.owned.parkedScopes waiting (mem_parkedList.mpr (Eq.trans new found)))
  · obtain ⟨entry, inside, rfl⟩ := holds
    have found := mem_heldList.mp inside
    rcases same (.held entry.occurrence) (fun h => h) with old | new
    · have old : t.slots.heldMap[entry.occurrence]? = s.slots.heldMap[entry.occurrence]? := old
      exact held ⟨entry, mem_heldList.mpr (by rw [← old]; exact found), rfl⟩
    · have there : u.slots.heldMap[entry.occurrence]?.map (·.scope) = some entry.scope := by
        have new : u.slots.heldMap[entry.occurrence]? = t.slots.heldMap[entry.occurrence]? := new
        rw [new]; exact found
      obtain ⟨v, held', scope⟩ := Option.map_eq_some_iff.mp there
      obtain ⟨at_, stands, _⟩ := formed.covered.held _ _ held'
      rw [← scope, at_] at gone
      exact gone stands

end K5bIdles

#print axioms K5bIdles.idle_after
