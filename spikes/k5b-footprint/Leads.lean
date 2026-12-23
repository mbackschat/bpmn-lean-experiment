module

public import Begins
import all Kernel.State
import all Kernel.State.Busy
import all Kernel.State.Items
import all Kernel.State.Wait
import all Kernel.Hooks
import all Kernel.Feature.Subscriptions
import all Kernel.Feature.Subscriptions.Conditions

/-! Scratch (K5b Q3, second half): the openings of a begin establish what its evaluation asks for (`K5bBegins.Hosting`,
`K5bBegins.Waiting`), so neither premise is empty. -/

@[expose] public section

namespace K5bLeads

open Kernel Kernel.Proofs.Concurrency.Equal K5bWaking K5bOpens K5bHung K5bHosted K5bCaught K5bOwn K5bBegins
open Kernel.Laws.State hiding ordered HangsOn
open Kernel.Laws.Flow (Visit)
open Kernel.Feature.Subscriptions
open K5bAccuracy (Wired)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v : UnitKey}

/-- `item`, stored under `key`, is what `one` of a run from `s` opened. -/
structure From (v : UnitKey) (one : Opened) (s : State) (key : ItemKey) (item : OpenItem) : Prop where
  keyed : Of v key.ordinal
  waits : key.occurrence = item.id.occurrence
  fresh : ∃ index, s.issueNext ≤ index ∧ item.id.occurrence.ordinal = .fresh v index
  element : item.element = one.element
  scope : item.scope = one.scope
  site : item.site = one.site
  picked : ∃ w kind released, one.pick w = .ok (some (kind, released))

theorem step_items {one : Opened} (at_ : Opening v t) (ran : one.step t = .ok u) : t.issueNext ≤ u.issueNext ∧
    ∀ (key : ItemKey) item, u.openItems[key]? = some item → t.openItems[key]? = some item ∨ From v one t key item := by
  unfold Opened.step at ran
  cases picked : one.pick t with
  | error => rw [picked] at ran; cases ran
  | ok found =>
    rw [picked] at ran
    cases found with
    | none => cases ran; exact ⟨Nat.le_refl _, fun _ _ => .inl⟩
    | some made =>
      obtain ⟨kind, released⟩ := made
      cases ran
      obtain ⟨_, _, _, _, shape⟩ := openSubscription_shape at_ kind one.element one.scope one.site released
      dsimp only
      rw [shape]
      refine ⟨Nat.le_add_right _ _, fun key item found => ?_⟩
      dsimp only at found
      rw [Std.ExtTreeMap.getElem?_insert] at found
      split at found
      · rename_i same
        cases Std.LawfulEqCmp.eq_of_compare same
        cases found
        exact .inr ⟨⟨_, rfl⟩, rfl, ⟨_, Nat.le_refl _, rfl⟩, rfl, rfl, rfl, ⟨t, kind, released, picked⟩⟩
      · exact .inl found

/-- **What stands after a run of openings** stood before it, or is what one of them opened. -/
theorem openAll_items : ∀ {run : List Opened} {t u : State}, Opening v t → openAll run t = .ok u → t.issueNext ≤ u.issueNext ∧
    ∀ (key : ItemKey) item, u.openItems[key]? = some item → t.openItems[key]? = some item ∨ ∃ one ∈ run, From v one t key item
  | [], t, _, _, ran => by cases ran; exact ⟨Nat.le_refl _, fun _ _ => .inl⟩
  | one :: rest, t, u, at_, ran => by
    rw [openAll, List.foldlM_cons] at ran
    cases first : one.step t with
    | error => rw [first] at ran; cases ran
    | ok mid =>
      rw [first] at ran
      obtain ⟨le, here⟩ := step_items at_ first
      obtain ⟨le', later⟩ := openAll_items (step_keeps at_ first).1 ran
      refine ⟨Nat.le_trans le le', fun key item found => ?_⟩
      rcases later key item found with found | ⟨one', inside, from_⟩
      · exact (here key item found).imp id fun from_ => ⟨one, List.mem_cons_self .., from_⟩
      · obtain ⟨index, above, named⟩ := from_.fresh
        exact .inr ⟨one', List.mem_cons_of_mem _ inside, { from_ with fresh := ⟨index, Nat.le_trans le above, named⟩ }⟩

/-- **`openBegun` leaves a begin that evaluates its own items**, where nothing hung on the begin before. -/
theorem openBegun_hosting (wired : Wired ctx) {host : Occurrence} {boundaries : Bool} {opened : Option ScopeOccurrenceId} {owner : Element}
    (declared : ctx.program.element? host.element = some owner) (keyed : host.id.element = host.element) (own : boundaries = true → Of v host.id.ordinal)
    (waits : boundaries = true → owner.envelope? = none → Laws.Flow.WaitsGateway owner) (scoped_ : opened.isSome = true → owner.scope?.isSome = true)
    (site : Site v host boundaries opened s) (bare : ∀ (key : ItemKey) item, s.openItems[key]? = some item → K5bBegins.hung host boundaries opened item = false)
    (ran : Registry.hooks.openBegun ctx host boundaries opened s = .ok t) (formed : WellFormed ctx.program t) : Hosting ctx v owner host boundaries opened t := by
  have ran : openAll (begunRun ctx host boundaries opened) s = .ok t := by rw [← openBegun_run site, ← Laws.Registry.hooks_openBegun]; exact ran
  have header := Laws.IL.element?_header declared
  have opensLevel : opened.isSome = true → Laws.Flow.OpensLevel ctx.program owner (ctx.program.children (some host.element)) := fun some_ => by
    obtain ⟨⟨scopeHeader, payload⟩, typed⟩ := Option.isSome_iff_exists.mp (scoped_ some_)
    exact .inl ⟨scopeHeader, payload, typed, by rw [← Laws.Step.scope?_header typed, header]⟩
  obtain ⟨-, still⟩ := openAll_keeps site.opening ran
  obtain ⟨-, items⟩ := openAll_items site.opening ran
  have made : ∀ (key : ItemKey) item, t.openItems[key]? = some item → K5bBegins.hung host boundaries opened item = true →
      ∃ one ∈ begunRun ctx host boundaries opened, From v one s key item := fun key item found asked =>
    (items key item found).elim (fun old => by rw [bare key item old] at asked; cases asked) id
  have entered : ∀ x, opened = some x → (∃ name index, x = host.scope.child name (.fresh v index)) ∧ ∃ entry, t.scopeOf? x = some entry ∧ entry.calledInstance = none := fun x named => by
    obtain ⟨child, entry, found, -, -, -, uncalled⟩ := site.entered x named
    exact ⟨child, entry, (still_scope still x).trans found, uncalled⟩
  refine { formed, entered, mine := fun key item found asked => ?_, each := fun key item found asked condition => ?_ }
  · obtain ⟨one, -, from_⟩ := made key item found asked
    exact from_.keyed
  obtain ⟨one, inside, from_⟩ := made key item found asked
  have named := formed.distinct.items _ _ found
  have stored := mem_itemList.mpr ⟨_, found⟩
  obtain ⟨index, above, numbered⟩ := from_.fresh
  have subscribes : ∃ subscription visit, Subscribes ctx owner one subscription visit := by
    obtain ⟨w, kind, released, picked⟩ := from_.picked
    rcases List.mem_append.mp inside with inside | inside
    · exact hostRun_of wired declared keyed waits one inside w kind released picked
    · cases opened with
      | none => cases inside
      | some x =>
        refine startsRun_of wired (opensLevel rfl) (fun child listed => ?_) (Laws.IL.element?_mem declared) one inside w kind released picked
        exact ⟨Laws.IL.mem_children listed, .inl (by rw [Laws.IL.children_parent listed, header])⟩
  obtain ⟨subscription, visit, of⟩ := subscribes
  -- Nothing belongs to the reservation an item hangs on.
  have unowning : (t.owners.getD item.id.occurrence ∅).keys = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun x among => ?_
    obtain ⟨entry, there, owned⟩ := Option.bind_eq_some_iff.mp ((formed.owners.members _ x).mp (Std.ExtTreeMap.mem_keys.mp among))
    rw [still.scopes] at there
    exact site.opening.unowning x entry _ index above there owned numbered
  have where_ : (one.scope = host.scope ∧ ∀ id, one.site.host? = some id → boundaries = true ∧ id = host.id) ∧ (one.site.host? = none → False) ∨
      opened = some one.scope ∧ one.site.host? = none := by
    rcases List.mem_append.mp inside with inside | inside
    · have steady := (hostRun_steady (v := v) (opened := opened) wired declared own waits one inside).2
      refine .inl ⟨steady, fun none_ => ?_⟩
      unfold K5bBegins.hung OpenItem.attachedTo OpenItem.passive at asked
      rw [from_.site, none_] at asked
      have unhosted : one.site.passive = false := by
        unfold hostRun at inside
        cases boundaries with
        | false => cases inside
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ite_false, declared, Option.bind_some] at inside
          cases has : owner.envelope? with
          | some =>
            simp only [has] at inside
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp inside; rfl
          | none =>
            obtain ⟨_, _, _, gated, _⟩ := waits rfl has
            simp only [has, gated] at inside
            obtain ⟨flow, _, rfl⟩ := List.mem_map.mp inside
            unfold armOne; split <;> rfl
      rw [unhosted] at asked
      simp at asked
    · cases opened with
      | none => cases inside
      | some x => obtain ⟨-, rfl, none_⟩ := startsRun_steady (v := v) (host := host) (boundaries := boundaries) wired (opensLevel rfl) one inside; exact .inr ⟨rfl, none_⟩
  have recorded : ∀ occurrence, t.occurrenceMap[item.id.occurrence]? = some occurrence → occurrence.scope = item.scope := fun occurrence record => by
    obtain ⟨waited, listed, same, -, scope⟩ := formed.owned.itemOccurrences _ stored
    obtain ⟨k, at_⟩ := mem_occurrenceList.mp listed
    have : k = waited.id := formed.distinct.occurrencesKeyed _ _ at_ |>.symm
    rw [this, same, record] at at_
    cases at_; exact scope
  have shared : Of v item.id.ordinal ∧ Of v item.id.occurrence.ordinal := ⟨named ▸ from_.keyed, index, numbered⟩
  rcases where_ with ⟨⟨there, hosts⟩, hosted⟩ | ⟨there, unhosted⟩
  · cases sited : one.site.host? with
    | none => exact (hosted sited).elim
    | some id =>
      obtain ⟨asked, rfl⟩ := hosts id sited
      have home : homeOwner item = host.id := by unfold homeOwner OpenItem.attachedTo; rw [from_.site, sited]; rfl
      have framing : Framing host v t := by unfold Framing; rw [still.owners, still.scopes]; exact site.framing asked
      have scope := from_.scope.trans there
      exact {
        keyed := shared.1, numbered := shared.2, homed := home ▸ own asked
        frames := fun x inside => by
          rw [home] at inside
          obtain ⟨⟨name, index, same⟩, -⟩ := framing x (Std.ExtTreeMap.mem_keys.mp inside)
          exact ⟨_, name, index, same⟩
        scope := .inl scope
        home := by unfold homeScope; rw [home, scope]; exact (ownScope_framed (own asked) framing fun c _ => .refl c t).2
        recorded := fun occurrence record => .inl ((recorded _ record).trans scope)
        subscribed := ⟨subscription, of.held, from_.element ▸ of.declared⟩
        hangs := of.hangs item from_.element from_.site }
  · have home : homeOwner item = item.id.occurrence := by unfold homeOwner OpenItem.attachedTo; rw [from_.site, unhosted]; rfl
    have within : Within v host.scope item.scope := by
      obtain ⟨⟨name, index, child⟩, -⟩ := site.entered _ there
      exact .inr ⟨name, index, from_.scope.trans child⟩
    exact {
      keyed := shared.1, numbered := shared.2, homed := home ▸ shared.2
      frames := fun x inside => by rw [home, unowning] at inside; cases inside
      scope := within
      home := by
        unfold homeScope State.ownScope State.localScope? State.ownedBy ownedIn
        rw [home, unowning]; exact within
      recorded := fun occurrence record => recorded _ record ▸ within
      subscribed := ⟨subscription, of.held, from_.element ▸ of.declared⟩
      hangs := of.hangs item from_.element from_.site }

/-- **`openCatch` leaves a catch that waits for its own item**, where nothing waited on its occurrence before. -/
theorem openCatch_waiting {occurrence : Occurrence} {subscription : Subscription} (at_ : Catching v occurrence s)
    (bare : ∀ (key : ItemKey) item, s.openItems[key]? = some item → item.id.occurrence ≠ occurrence.id)
    (ran : Registry.hooks.openCatch ctx subscription occurrence s = .ok t) (formed : WellFormed ctx.program t) : Waiting ctx v occurrence t := by
  rw [Laws.Registry.hooks_openCatch, openCatch_picks] at ran
  cases waits : catchWait ctx subscription occurrence s with
  | error => rw [waits] at ran; cases ran
  | ok kind =>
  rw [waits] at ran
  cases ran
  have opened := at_.begun.openItem kind
  refine { formed, stands := opened.stands, framing := ?_, mine := fun key item found asked => ?_ }
  · unfold Framing
    rw [show (s.openItem kind occurrence).owners = s.owners by simp [openItem_eq, putItem_eq], show (s.openItem kind occurrence).scopeMap = s.scopeMap by simp [openItem_eq, putItem_eq]]
    exact at_.framing
  · simp only [openItem_eq, putItem_eq, Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · rename_i same
      cases Std.LawfulEqCmp.eq_of_compare same
      cases found
      exact ⟨⟨_, by rw [at_.begun.issuing]⟩, rfl, rfl, rfl⟩
    · exact absurd (by simpa using asked) (bare key item found)

end K5bLeads

#print axioms K5bLeads.openBegun_hosting
#print axioms K5bLeads.openCatch_waiting
