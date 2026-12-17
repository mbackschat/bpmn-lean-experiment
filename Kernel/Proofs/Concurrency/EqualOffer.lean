module

public import Kernel.Proofs.Concurrency.EqualSettled
public import Kernel.Proofs.Step.Subscriptions
public import Kernel.Laws.Hooks.Refs
import all Kernel.State
import all Kernel.State.Busy
import all Kernel.State.Items
import all Kernel.State.Wait
import all Kernel.Hooks
import all Kernel.Feature.Subscriptions.Conditions

/-! # Spike: offering a write is local at the conditions that read the written name

Under `edge` a write is offered to every open Conditional item below it, the ones that do not read its name included
(`Feature.Subscriptions.passes` filters nothing there), so the offer rekinds items another unit may own. An item whose
recorded value is the one its condition has now (`Recorded`) is left as it was and does not fire: the offer is then a
step at the items that read a written name alone. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Laws.State Kernel.Feature.Subscriptions

/-! ## What an open item's condition reads as -/

/-- The value of an open item's condition now. -/
def reading (ctx : Ctx) (s : State) (item : OpenItem) (trigger : ConditionTrigger) : Except Failure Bool :=
  predicateHolds ctx s (homeScope s item) trigger.condition

/-- **The value last recorded is the one the condition has now.** -/
def Recorded (ctx : Ctx) (s : State) (item : OpenItem) : Prop :=
  ∀ trigger detail, itemCondition? ctx item = some trigger → item.kind.view.conditional = some detail →
    ∃ value, detail.lastValue = some value ∧ reading ctx s item trigger = .ok value

/-- `t` is `s` but for what its open items wait for and the signals batched. -/
structure Rekinded (s t : State) : Prop where
  rest : t = { s with openItems := t.openItems, reachIn := t.reachIn, reporting := t.reporting, batchSignals := t.batchSignals }

theorem Rekinded.refl (s : State) : Rekinded s s := ⟨rfl⟩

theorem Rekinded.owners {s t : State} (kin : Rekinded s t) : t.owners = s.owners := by rw [kin.rest]
theorem Rekinded.scopeMap {s t : State} (kin : Rekinded s t) : t.scopeMap = s.scopeMap := by rw [kin.rest]
theorem Rekinded.variables {s t : State} (kin : Rekinded s t) : t.variables = s.variables := by rw [kin.rest]
theorem Rekinded.clock {s t : State} (kin : Rekinded s t) : t.logicalTimeMs = s.logicalTimeMs := by rw [kin.rest]

theorem Rekinded.trans {s t u : State} (one : Rekinded s t) (two : Rekinded t u) : Rekinded s u := by
  obtain ⟨one⟩ := one; obtain ⟨two⟩ := two
  constructor; rw [two, one]

theorem homeScope_congr {s t : State} (owners : t.owners = s.owners) (scopes : t.scopeMap = s.scopeMap) (item : OpenItem) :
    homeScope t item = homeScope s item := by
  simp only [homeScope, State.ownScope, State.localScope?, State.ownedBy, owners, scopes]

theorem reading_congr {ctx : Ctx} {s t : State} (owners : t.owners = s.owners) (scopes : t.scopeMap = s.scopeMap)
    (variables : t.variables = s.variables) (clock : t.logicalTimeMs = s.logicalTimeMs) (item : OpenItem) (trigger : ConditionTrigger) :
    reading ctx t item trigger = reading ctx s item trigger := by
  have context : t.evalContext ctx.program (homeScope s item) = s.evalContext ctx.program (homeScope s item) := by
    simp only [State.evalContext, clock, visible_congr scopes variables]
  simp only [reading, homeScope_congr owners scopes, predicateHolds, context]

theorem Rekinded.reading {ctx : Ctx} {s t : State} (kin : Rekinded s t) (item : OpenItem) (trigger : ConditionTrigger) :
    reading ctx t item trigger = reading ctx s item trigger := by
  exact reading_congr kin.owners kin.scopeMap kin.variables kin.clock item trigger

/-- A reading that waits for `trigger`: whose home or kind alone differ read alike. -/
theorem reading_item {ctx : Ctx} {s : State} {item other : OpenItem} (id : other.id = item.id) (site : other.site = item.site)
    (scope : other.scope = item.scope) (trigger : ConditionTrigger) : reading ctx s other trigger = reading ctx s item trigger := by
  simp only [reading, homeScope, homeOwner, OpenItem.attachedTo, id, site, scope]

/-- A kind that waits for a condition is the Conditional's. -/
theorem conditional_kind {kind : OpenKind} {detail : ConditionalWaitDetail} (found : kind.view.conditional = some detail) :
    kind = .conditional detail := by
  cases kind <;> simp only [OpenKind.view] at found
  all_goals first | (cases found; rfl) | (split at found <;> cases found) | cases found

/-! ## One evaluation -/

/-- The item with its reading recorded. -/
def noted (item : OpenItem) (detail : ConditionalWaitDetail) (value : Bool) : OpenItem :=
  { item with kind := .conditional { detail with lastValue := some value } }

/-- What an evaluation under `edge` does: it records the reading, and fires the item where it turned true. -/
theorem evaluateItem_edge {ctx : Ctx} (edge : ctx.program.options.conditionalRetrigger = .edge) {item : OpenItem} {trigger : ConditionTrigger}
    {s t : State} {fires : Bool} (ran : evaluateItem ctx item trigger s = .ok (t, fires)) :
    (item.kind.view.conditional = none ∧ t = s ∧ fires = false) ∨
      ∃ detail value, item.kind.view.conditional = some detail ∧ reading ctx s item trigger = .ok value ∧
        t = s.rekindItem item.id (.conditional { detail with lastValue := some value }) ∧ fires = (value && detail.lastValue != some true) := by
  unfold evaluateItem at ran
  cases found : item.kind.view.conditional with
  | none => simp only [found] at ran; cases ran; exact .inl ⟨rfl, rfl, rfl⟩
  | some detail =>
    simp only [found] at ran
    obtain ⟨value, read, ran⟩ := Laws.Step.bind_ok ran
    rw [edge] at ran
    cases ran
    exact .inr ⟨detail, value, rfl, read, rfl, rfl⟩

theorem evaluateItem_runs {ctx : Ctx} (edge : ctx.program.options.conditionalRetrigger = .edge) {item : OpenItem} {trigger : ConditionTrigger}
    {s : State} {detail : ConditionalWaitDetail} {value : Bool} (found : item.kind.view.conditional = some detail)
    (read : reading ctx s item trigger = .ok value) :
    evaluateItem ctx item trigger s =
      .ok (s.rekindItem item.id (.conditional { detail with lastValue := some value }), value && detail.lastValue != some true) := by
  unfold evaluateItem
  simp only [found]
  rw [show predicateHolds ctx s (homeScope s item) trigger.condition = .ok value from read]
  simp only [bind, Except.bind, edge]

/-! ## One write's evaluations, from two states -/

section Scan

variable {asked : ElementId → Bool}

/-- Two item maps that hold the same items of the asked elements. -/
def SameAsked (asked : ElementId → Bool) (m m' : OpenItems) : Prop :=
  ∀ k : ItemKey, (m'[k]?).filter (asked ·.element) = (m[k]?).filter (asked ·.element)

/-- The same item but for what it waits for. -/
structure Seat (was item : OpenItem) : Prop where
  id : was.id = item.id
  position : was.position = item.position
  element : was.element = item.element
  scope : was.scope = item.scope
  site : was.site = item.site

/-- What evaluating asked items makes of `s`: it changes what they wait for, and no item of another element. -/
structure Evaluated (asked : ElementId → Bool) (s t : State) : Prop where
  kin : Rekinded s t
  other : ∀ k : ItemKey, (t.openItems[k]?).filter (!asked ·.element) = (s.openItems[k]?).filter (!asked ·.element)
  seats : ∀ (k : ItemKey) item, t.openItems[k]? = some item → ∃ was, s.openItems[k]? = some was ∧ Seat was item

theorem Evaluated.of_items {s t : State} (kin : Rekinded s t) (items : t.openItems = s.openItems) : Evaluated asked s t :=
  ⟨kin, fun k => by rw [items], fun _ item found => ⟨item, items ▸ found, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem Evaluated.refl (s : State) : Evaluated asked s s := .of_items (.refl s) rfl

theorem Evaluated.trans {s t u : State} (one : Evaluated asked s t) (two : Evaluated asked t u) : Evaluated asked s u where
  kin := one.kin.trans two.kin
  other k := (two.other k).trans (one.other k)
  seats k item found := by
    obtain ⟨mid, at_, a⟩ := two.seats k item found
    obtain ⟨was, at', b⟩ := one.seats k mid at_
    exact ⟨was, at', b.id.trans a.id, b.position.trans a.position, b.element.trans a.element, b.scope.trans a.scope, b.site.trans a.site⟩

/-- An item of another element is found where it was. -/
theorem Evaluated.found {s t : State} (made : Evaluated asked s t) {k : ItemKey} {item : OpenItem} (held : s.openItems[k]? = some item)
    (other : asked item.element = false) : t.openItems[k]? = some item := by
  have at_ := made.other k
  rw [held] at at_
  exact (Option.filter_eq_some_iff.mp (at_.trans (by simp [Option.filter, other]))).1

/-- What one write is offered to, read off the items of `s`: an asked item sits under a key of asked ones, and any other sits
in `s` as it is listed, its condition's value recorded. -/
structure Offered (ctx : Ctx) (asked : ElementId → Bool) (s : State) (offered : List (OpenItem × ConditionTrigger)) : Prop where
  asks : ∀ p ∈ offered, asked p.1.element = true → ∀ item, s.openItems[p.1.id]? = some item → asked item.element = true
  other : ∀ p ∈ offered, asked p.1.element = false →
    s.openItems[p.1.id]? = some p.1 ∧ itemCondition? ctx p.1 = some p.2 ∧ Recorded ctx s p.1

theorem Offered.sub {ctx : Ctx} {s : State} {all some_ : List (OpenItem × ConditionTrigger)} (here : Offered ctx asked s all)
    (inside : ∀ p ∈ some_, p ∈ all) : Offered ctx asked s some_ :=
  ⟨fun p member => here.asks p (inside p member), fun p member => here.other p (inside p member)⟩

theorem Recorded.evaluated {ctx : Ctx} {s t : State} {item : OpenItem} (recorded : Recorded ctx s item) (kin : Rekinded s t) : Recorded ctx t item :=
  fun trigger detail one two =>
    let ⟨value, last, read⟩ := recorded trigger detail one two
    ⟨value, last, by rw [kin.reading]; exact read⟩

theorem Offered.evaluated {ctx : Ctx} {s t : State} {offered : List (OpenItem × ConditionTrigger)} (here : Offered ctx asked s offered)
    (made : Evaluated asked s t) : Offered ctx asked t offered where
  asks p inside held item found := by
    obtain ⟨was, at_, seat⟩ := made.seats _ item found
    exact seat.element ▸ here.asks p inside held was at_
  other p inside held := by
    obtain ⟨stored, conditioned, recorded⟩ := here.other p inside held
    exact ⟨made.found stored held, conditioned, recorded.evaluated made.kin⟩

/-- The step the write's evaluations fold. -/
def offerStep (ctx : Ctx) (acc : State × List OpenItem) (p : OpenItem × ConditionTrigger) : Except Failure (State × List OpenItem) := do
  let (state, fires) ← evaluateItem ctx p.1 p.2 acc.1
  pure (state, if fires then acc.2 ++ [p.1] else acc.2)

theorem rekindItem_rekinded (s : State) (id : ItemKey) (kind : OpenKind) : Rekinded s (s.rekindItem id kind) :=
  ⟨by simp only [rekindItem_eq]⟩

theorem rekindItem_found (s : State) (id : ItemKey) (kind : OpenKind) (k : ItemKey) :
    (s.rekindItem id kind).openItems[k]? = if id = k then (s.openItems[k]?).map ({ · with kind }) else s.openItems[k]? := by
  simp only [rekindItem_eq, Std.ExtTreeMap.getElem?_modify, Std.LawfulEqCmp.compare_eq_iff_eq]
  split
  · rename_i same; subst same; rfl
  · rfl

/-- Recording an asked item's value evaluates it. -/
theorem rekindItem_evaluated {s : State} {id : ItemKey} (kind : OpenKind)
    (asks : ∀ item, s.openItems[id]? = some item → asked item.element = true) : Evaluated asked s (s.rekindItem id kind) where
  kin := rekindItem_rekinded s id kind
  other k := by
    rw [rekindItem_found]
    split
    · rename_i same; subst same
      cases found : s.openItems[id]? with
      | none => rfl
      | some item => simp [Option.filter, asks item found]
    · rfl
  seats k item found := by
    rw [rekindItem_found] at found
    split at found
    · obtain ⟨was, at_, rfl⟩ := Option.map_eq_some_iff.mp found; exact ⟨was, at_, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨item, found, rfl, rfl, rfl, rfl, rfl⟩

/-- **An item whose value is recorded is left as it was, and does not fire.** -/
theorem offerStep_recorded {ctx : Ctx} (edge : ctx.program.options.conditionalRetrigger = .edge) {s : State} {fired : List OpenItem}
    {p : OpenItem × ConditionTrigger} (stored : s.openItems[p.1.id]? = some p.1) (conditioned : itemCondition? ctx p.1 = some p.2)
    (recorded : Recorded ctx s p.1) : ∃ t, offerStep ctx (s, fired) p = .ok (t, fired) ∧ Rekinded s t ∧ t.openItems = s.openItems := by
  unfold offerStep
  cases found : p.1.kind.view.conditional with
  | none =>
    have : evaluateItem ctx p.1 p.2 s = .ok (s, false) := by unfold evaluateItem; simp only [found]
    exact ⟨s, by simp only [this]; rfl, .refl s, rfl⟩
  | some detail =>
    obtain ⟨value, last, read⟩ := recorded p.2 detail conditioned found
    have quiet : (value && detail.lastValue != some true) = false := by rw [last]; cases value <;> simp
    refine ⟨_, by simp only [evaluateItem_runs edge found read, quiet]; rfl, rekindItem_rekinded s _ _, ?_⟩
    refine Std.ExtTreeMap.ext_getElem? fun k => ?_
    rw [rekindItem_found]
    split
    · rename_i same; subst same
      have kind : p.1.kind = .conditional { detail with lastValue := some value } := by
        have whole : ({ detail with lastValue := some value } : ConditionalWaitDetail) = detail := by rw [← last]
        rw [whole]; exact conditional_kind found
      rw [stored, Option.map_some, ← kind]
    · rfl

theorem offerFold_recorded {ctx : Ctx} (edge : ctx.program.options.conditionalRetrigger = .edge) :
    ∀ (skipped rest : List (OpenItem × ConditionTrigger)) {s : State} {fired : List OpenItem}, Offered ctx asked s (skipped ++ rest) →
      (∀ p ∈ skipped, asked p.1.element = false) →
      ∃ t, (skipped ++ rest).foldlM (offerStep ctx) (s, fired) = rest.foldlM (offerStep ctx) (t, fired) ∧ Rekinded s t ∧ t.openItems = s.openItems
  | [], rest, s, fired, _, _ => ⟨s, rfl, .refl s, rfl⟩
  | p :: skipped, rest, s, fired, here, others => by
    obtain ⟨stored, conditioned, recorded⟩ := here.other p (by simp) (others p (by simp))
    obtain ⟨t, ran, kin, items⟩ := offerStep_recorded edge (fired := fired) stored conditioned recorded
    have here' : Offered ctx asked t (p :: skipped ++ rest) := here.evaluated (.of_items kin items)
    obtain ⟨u, rest_, kin', items'⟩ := offerFold_recorded edge skipped rest (s := t) (fired := fired)
      (here'.sub fun q inside => List.mem_cons_of_mem _ inside) fun q inside => others q (.tail _ inside)
    exact ⟨u, by rw [List.cons_append, List.foldlM_cons, ran]; exact rest_, kin.trans kin', items'.trans items⟩

theorem sameAsked_rekind {s s' : State} (agree : SameAsked asked s.openItems s'.openItems) (id : ItemKey) (kind : OpenKind) :
    SameAsked asked (s.rekindItem id kind).openItems (s'.rekindItem id kind).openItems := fun k => by
  have at_ := agree k
  rw [rekindItem_found, rekindItem_found]
  split
  · have same : ∀ o : Option OpenItem, (o.map ({ · with kind })).filter (asked ·.element) =
        (o.filter (asked ·.element)).map ({ · with kind }) := fun o => by
      cases o with
      | none => rfl
      | some item => simp only [Option.map_some, Option.filter]; split <;> rfl
    rw [same, same, at_]
  · exact at_

/-- **One write's evaluations read the asked items alone.** From two states whose asked items and their conditions' values
agree, and whose other offered items have their values recorded, the same items fire, asked ones, they are recorded alike
and the others stay. -/
theorem offerFold_same {ctx : Ctx} (edge : ctx.program.options.conditionalRetrigger = .edge) :
    ∀ (offered : List (OpenItem × ConditionTrigger)) (offered' : List (OpenItem × ConditionTrigger)) {s s' t : State} {fired fired' : List OpenItem},
      Offered ctx asked s offered → Offered ctx asked s' offered' →
      offered.filter (asked ·.1.element) = offered'.filter (asked ·.1.element) → SameAsked asked s.openItems s'.openItems →
      (∀ p ∈ offered, asked p.1.element = true → reading ctx s' p.1 p.2 = reading ctx s p.1 p.2) →
      offered.foldlM (offerStep ctx) (s, fired) = .ok (t, fired') →
      ∃ t', offered'.foldlM (offerStep ctx) (s', fired) = .ok (t', fired') ∧ SameAsked asked t.openItems t'.openItems ∧
        Evaluated asked s t ∧ Evaluated asked s' t' ∧ ∀ i ∈ fired', i ∈ fired ∨ ∃ p ∈ offered, p.1 = i ∧ asked i.element = true
  | [], offered', s, s', t, fired, fired', _, here', same, agree, _, ran => by
    cases ran
    have others : ∀ p ∈ offered', asked p.1.element = false := fun p inside => by
      have := List.filter_eq_nil_iff.mp same.symm p inside; simpa using this
    obtain ⟨u, ran', kin, items⟩ := offerFold_recorded edge offered' [] (s := s') (fired := fired) (by simpa using here') others
    exact ⟨u, by rw [List.append_nil] at ran'; exact ran', by rw [items]; exact agree, .refl _, .of_items kin items, fun i inside => .inl inside⟩
  | p :: offered, offered', s, s', t, fired, fired', here, here', same, agree, read, ran => by
    have later : Offered ctx asked s offered := here.sub fun q inside => .tail _ inside
    rw [List.foldlM_cons] at ran
    obtain ⟨⟨mid, between⟩, one, ran⟩ := Laws.Step.bind_ok ran
    cases asks : asked p.1.element with
    | false =>
      obtain ⟨stored, conditioned, recorded⟩ := here.other p (.head _) asks
      obtain ⟨t₁, ran₁, kin, items⟩ := offerStep_recorded edge (fired := fired) stored conditioned recorded
      rw [ran₁] at one; cases one
      have made : Evaluated asked s mid := .of_items kin items
      obtain ⟨t', ran', agree', made₁, made₂, fires⟩ := offerFold_same edge offered offered' (later.evaluated made) here'
        (by rw [← same, List.filter_cons_of_neg (by simp [asks])]) (by rw [items]; exact agree)
        (fun q inside held => by rw [kin.reading]; exact read q (.tail _ inside) held) ran
      exact ⟨t', ran', agree', made.trans made₁, made₂, fun i inside => (fires i inside).imp id fun ⟨q, member, rest⟩ => ⟨q, .tail _ member, rest⟩⟩
    | true =>
      rw [List.filter_cons_of_pos (by simp [asks])] at same
      obtain ⟨skipped, rest, rfl, others, -, left⟩ := List.filter_eq_cons_iff.mp same.symm
      obtain ⟨s₁, ran₁, kin₁, items₁⟩ := offerFold_recorded edge skipped (p :: rest) (s := s') (fired := fired) here'
        fun q inside => by simpa using others q inside
      have here₁ := here'.evaluated (.of_items kin₁ items₁)
      have read₁ : reading ctx s₁ p.1 p.2 = reading ctx s p.1 p.2 := (kin₁.reading _ _).trans (read p (.head _) asks)
      have agree₁ : SameAsked asked s.openItems s₁.openItems := by rw [items₁]; exact agree
      unfold offerStep at one
      obtain ⟨⟨evaluated, fires⟩, evaluation, one⟩ := Laws.Step.bind_ok one
      cases one
      obtain ⟨s₂, evaluation₂, made, made₂, agree₂⟩ : ∃ s₂, evaluateItem ctx p.1 p.2 s₁ = .ok (s₂, fires) ∧
          Evaluated asked s mid ∧ Evaluated asked s₁ s₂ ∧ SameAsked asked mid.openItems s₂.openItems := by
        rcases evaluateItem_edge edge evaluation with ⟨none_, rfl, rfl⟩ | ⟨detail, value, found, read₀, rfl, rfl⟩
        · exact ⟨s₁, by unfold evaluateItem; simp only [none_], .refl _, .refl _, agree₁⟩
        · exact ⟨_, evaluateItem_runs edge found (read₁.trans read₀), rekindItem_evaluated _ (here.asks p (.head _) asks),
            rekindItem_evaluated _ (here₁.asks p (by simp) asks), sameAsked_rekind agree₁ _ _⟩
      obtain ⟨t', ran', agree', made₃, made₄, fires'⟩ := offerFold_same edge offered rest (later.evaluated made)
        ((here₁.sub fun q inside => by simp [inside]).evaluated made₂) left.symm agree₂ (fun q inside held => by
          rw [made₂.kin.reading, kin₁.reading, made.kin.reading]; exact read q (.tail _ inside) held) ran
      refine ⟨t', ?_, agree', made.trans made₃, ((Evaluated.of_items kin₁ items₁).trans made₂).trans made₄, fun i inside => ?_⟩
      · rw [ran₁, List.foldlM_cons]
        have : offerStep ctx (s₁, fired) p = .ok (s₂, if fires then fired ++ [p.1] else fired) := by
          unfold offerStep; simp only [evaluation₂]; rfl
        rw [this]; exact ran'
      · rcases fires' i inside with old | ⟨q, member, rest⟩
        · split at old
          · rcases List.mem_append.mp old with old | new
            · exact .inl old
            · cases List.mem_singleton.mp new; exact .inr ⟨p, .head _, rfl, asks⟩
          · exact .inl old
        · exact .inr ⟨q, .tail _ member, rest⟩

/-! ## What a contest fires -/

theorem foldl_keeps {α β : Type} {P : α → Prop} {f : α → β → α} : ∀ (entries : List β), (∀ a, ∀ b ∈ entries, P a → P (f a b)) →
    ∀ a, P a → P (entries.foldl f a)
  | [], _, _, held => held
  | b :: rest, step, a, held => foldl_keeps rest (fun a b inside => step a b (.tail _ inside)) _ (step a b (.head _) held)

/-- A contest's walk fires its members and the firings already pending. -/
theorem walk_from {ctx : Ctx} {withdraws : OpenItem → OpenItem → Bool} {pending contest firings : List OpenItem}
    (ran : walk ctx withdraws pending contest = .ok firings) : ∀ x ∈ firings, x ∈ pending ∨ x ∈ contest := by
  let P : List OpenItem × List OpenItem → Prop := fun progress =>
    (∀ a ∈ progress.1, a ∈ contest) ∧ ∀ x ∈ progress.2, x ∈ pending ∨ x ∈ contest
  have fire : ∀ (progress : List OpenItem × List OpenItem) (member : OpenItem), P progress → (member ∈ pending ∨ member ∈ contest) →
      P (progress.1.filter fun other => other.id != member.id && !withdraws member other, progress.2 ++ [member]) :=
    fun progress member held named => ⟨fun a inside => held.1 a (List.mem_filter.mp inside).1, fun x inside => by
      rcases List.mem_append.mp inside with old | new
      · exact held.2 x old
      · rw [List.mem_singleton.mp new]; exact named⟩
  unfold walk at ran
  obtain ⟨⟨live, fired⟩, folded, ran⟩ := Laws.Step.bind_ok ran
  have first : P (pending.foldl (fun progress member =>
      if progress.1.any (·.id == member.id) then
        (progress.1.filter fun other => other.id != member.id && !withdraws member other, progress.2 ++ [member])
      else progress) (contest, [])) := by
    refine foldl_keeps _ (fun progress member inside held => ?_) _ ⟨fun _ inside => inside, by simp⟩
    split
    · exact fire progress member held (.inl inside)
    · exact held
  have after := Laws.foldlM_holds (holds := P) _ (fun progress choice next _ held stepped => by
      dsimp only at stepped
      split at stepped
      · cases stepped
      · cases stepped
        exact foldl_keeps _ (fun current member inside now => fire current member now (.inr (held.1 member (List.mem_filter.mp inside).1))) _ held)
    _ _ first folded
  dsimp only at ran
  split at ran
  · cases ran; exact after.2
  · cases ran

/-- The contests of `fired` fire its members and the firings already pending, whatever withdraws whatever. -/
theorem contests_from {ctx : Ctx} {withdraws : OpenItem → OpenItem → Bool} {pending fired : List OpenItem} {last : List OpenItem × List ItemKey}
    (ran : fired.foldlM (fun ((firings, handled) : List OpenItem × List ItemKey) item => do
      if handled.contains item.id then pure (firings, handled)
      else
        match contestOf (fun a b => withdraws a b || withdraws b a) fired fired.length [item] with
        | [only] => pure (firings ++ [only], handled ++ [only.id])
        | contest => pure (firings ++ (← walk ctx withdraws pending contest), handled ++ contest.map fun i : OpenItem => i.id))
      (([] : List OpenItem), ([] : List ItemKey)) = .ok last) : ∀ x ∈ last.1, x ∈ pending ∨ x ∈ fired := by
  refine Laws.foldlM_holds (holds := fun pair : List OpenItem × List ItemKey => ∀ x ∈ pair.1, x ∈ pending ∨ x ∈ fired) _
    (fun pair item next inside held stepped => ?_) _ _ (by simp) ran
  have member : ∀ x, ∀ fuel linked, x ∈ contestOf linked fired fuel [item] → x ∈ fired := fun x fuel linked within =>
    Laws.Subscriptions.contestOf_sub fuel [item] (fun m same => by rw [List.mem_singleton.mp same]; exact inside) x within
  obtain ⟨firings', handled'⟩ := pair
  dsimp only at stepped
  split at stepped
  · cases stepped; exact held
  · split at stepped
    · rename_i only contested
      cases stepped
      intro x inside
      rcases List.mem_append.mp inside with old | new
      · exact held x old
      · rw [List.mem_singleton.mp new]
        exact .inr (member only _ _ (by rw [contested]; exact List.mem_singleton_self _))
    · obtain ⟨walked, walking, stepped⟩ := Laws.Step.bind_ok stepped
      cases stepped
      intro x inside
      rcases List.mem_append.mp inside with old | new
      · exact held x old
      · exact (walk_from walking x new).imp id (member x _ _)

theorem resolveContests_from {ctx : Ctx} {state : State} {earlier fired firings : List OpenItem}
    (ran : resolveContests ctx state earlier fired = .ok firings) : ∀ x ∈ firings, x ∈ earlier ∨ x ∈ fired := by
  unfold resolveContests at ran
  dsimp only at ran
  obtain ⟨⟨found, handled⟩, folded, ran⟩ := Laws.Step.bind_ok ran
  have kept : ∀ x ∈ found, x ∈ earlier ∨ x ∈ fired := fun x inside =>
    (contests_from folded x inside).imp (fun h => (List.mem_filter.mp h).1) fun h => (List.mem_filter.mp h).1
  split at ran
  · obtain ⟨_, thrown, _⟩ := Laws.Step.bind_ok ran
    cases thrown
  · cases ran; exact kept

/-- Binds whose first part is the same and whose second parts agree on what it gives are the same. -/
theorem bind_congr_ok {ε α β : Type} {x : Except ε α} {f g : α → Except ε β} (same : ∀ a, x = .ok a → f a = g a) : x >>= f = x >>= g := by
  cases x with
  | error _ => rfl
  | ok a => exact same a rfl

/-- **What contests resolve to reads the state through what each item's firing withdraws and whom it overtakes.** -/
theorem resolveContests_congr {ctx : Ctx} {t t' : State} {earlier fired : List OpenItem}
    (taken : ∀ i ∈ earlier ++ fired, withdrawnBy ctx t' i = withdrawnBy ctx t i)
    (over : ∀ sequence : List OpenItem, (∀ i ∈ sequence, i ∈ earlier ++ fired) → overtakes ctx t' sequence = overtakes ctx t sequence) :
    resolveContests ctx t' earlier fired = resolveContests ctx t earlier fired := by
  have claims : (earlier.filter fun item => (withdrawal ctx item).isSome).flatMap (withdrawnBy ctx t') =
      (earlier.filter fun item => (withdrawal ctx item).isSome).flatMap (withdrawnBy ctx t) :=
    flatMap_same _ fun i inside => taken i (List.mem_append_left _ (List.mem_filter.mp inside).1)
  have takes : ∀ p : OpenItem → Bool, ((fired.filter p).map fun item => (item.id, withdrawnBy ctx t' item)) =
      (fired.filter p).map fun item => (item.id, withdrawnBy ctx t item) := fun p =>
    List.map_congr_left fun i inside => by rw [taken i (List.mem_append_right _ (List.mem_filter.mp inside).1)]
  unfold resolveContests
  dsimp only
  rw [claims, takes]
  refine bind_congr_ok fun found ran => ?_
  have inside : ∀ i ∈ earlier ++ found.1, i ∈ earlier ++ fired := fun i h => by
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ h
    · exact (contests_from ran i h).elim (fun h => List.mem_append_left _ (List.filter_sublist.subset h))
        fun h => List.mem_append_right _ (List.filter_sublist.subset h)
  obtain ⟨found, handled⟩ := found
  dsimp only
  rw [over _ inside]

/-! ## One write offered, from two states -/

/-- The order one write's offers are evaluated in. -/
def offerLe (ctx : Ctx) (s : State) (left right : OpenItem × ConditionTrigger) : Bool :=
  depth s left.1 < depth s right.1 || (depth s left.1 == depth s right.1 && ctx.positionLe left.1.position right.1.position)

/-- The step `offerWrites` folds: one write offered. -/
def offerOne (ctx : Ctx) (acc : State × List OpenItem) (write : WriteEvent) : Except Failure (State × List OpenItem) := do
  let (state, fired) ← ((writeCandidates ctx acc.1 write).mergeSort (offerLe ctx acc.1)).foldlM (offerStep ctx) (acc.1, [])
  let firings ← resolveContests ctx state acc.2 fired
  pure (fireAll (some write) firings state, acc.2 ++ firings)

theorem offerWrites_eq (ctx : Ctx) (writes : List WriteEvent) (s : State) :
    offerWrites ctx writes s = (writes.foldlM (offerOne ctx) (s, [])).map (·.1) := by
  unfold offerWrites
  show (writes.foldlM (offerOne ctx) (s, []) >>= fun pair => pure pair.1) = _
  cases writes.foldlM (offerOne ctx) (s, []) <;> rfl

theorem fireAll_eq (write : Option WriteEvent) : ∀ (items : List OpenItem) (s : State), fireAll write items s =
    { s with batchSignals := s.batchSignals ++ items.map fun item => .fire item.id (.condition write) }
  | [], s => by simp [fireAll]
  | item :: rest, s => by
    have := fireAll_eq write rest (s.signal (.fire item.id (.condition write)))
    unfold fireAll at this ⊢
    rw [List.foldl_cons, this]
    simp only [signal_eq, List.map_cons, List.append_assoc, List.singleton_append]

theorem fireAll_evaluated (write : Option WriteEvent) (items : List OpenItem) (s : State) : Evaluated asked s (fireAll write items s) := by
  rw [fireAll_eq]; exact .of_items ⟨rfl⟩ rfl

/-- What the offer reads of one asked item beside the item itself is the same in both states. -/
structure Alike (ctx : Ctx) (s s' : State) (item : OpenItem) : Prop where
  home : homeScope s' item = homeScope s item
  depth : depth s' item = depth s item
  subtree : ∀ owner, s'.inSubtree owner (homeScope s item) = s.inSubtree owner (homeScope s item)
  reads : ∀ trigger, itemCondition? ctx item = some trigger → reading ctx s' item trigger = reading ctx s item trigger

theorem Rekinded.home {s t : State} (kin : Rekinded s t) (item : OpenItem) : homeScope t item = homeScope s item :=
  homeScope_congr kin.owners kin.scopeMap item

theorem Rekinded.depth {s t : State} (kin : Rekinded s t) (item : OpenItem) : depth t item = depth s item := by
  have scopes := kin.scopeMap
  have walk : ∀ fuel current levels, depth.go t fuel current levels = depth.go s fuel current levels := by
    intro fuel
    induction fuel with
    | zero => intro _ _; rfl
    | succ fuel ih =>
      intro current levels
      unfold depth.go
      simp only [State.scopeOf?, scopes]
      generalize Option.bind _ _ = up
      cases up with
      | none => rfl
      | some parent => exact ih _ _
  simp only [Feature.Subscriptions.depth, scopes]; exact walk _ _ _

theorem Rekinded.subtree {s t : State} (kin : Rekinded s t) (owner x : ScopeOccurrenceId) : t.inSubtree owner x = s.inSubtree owner x :=
  inSubtree_seen (fun y _ => by simp only [Cell.Agree, kin.scopeMap]) owner

theorem Seat.home {was item : OpenItem} (seat : Seat was item) (s : State) : homeScope s item = homeScope s was := by
  simp only [homeScope, homeOwner, OpenItem.attachedTo, seat.id, seat.site, seat.scope]

theorem Seat.depth {was item : OpenItem} (seat : Seat was item) (s : State) : depth s item = depth s was := by
  have passive : item.passive = was.passive := by unfold OpenItem.passive; rw [seat.site]
  simp only [Feature.Subscriptions.depth, passive, seat.scope]

theorem Alike.evaluated {ctx : Ctx} {s s' t t' : State} {was item : OpenItem} (alike : Alike ctx s s' was) (kin : Rekinded s t)
    (kin' : Rekinded s' t') (seat : Seat was item) : Alike ctx t t' item where
  home := by rw [kin'.home, kin.home, seat.home, seat.home, alike.home]
  depth := by rw [kin'.depth, kin.depth, seat.depth, seat.depth, alike.depth]
  subtree owner := by rw [kin'.subtree, kin.subtree, kin.home, seat.home]; exact alike.subtree owner
  reads trigger conditioned := by
    rw [kin'.reading, kin.reading, reading_item seat.id.symm seat.site.symm seat.scope.symm, reading_item seat.id.symm seat.site.symm seat.scope.symm]
    exact alike.reads trigger (by rw [← conditioned, itemCondition?, itemCondition?, seat.element])

/-- Two states a write is offered in alike: each well-formed, the asked items the same and read alike, and the recorded value of
every other open Conditional the one it has now. -/
structure Twinned (ctx : Ctx) (asked : ElementId → Bool) (s s' : State) : Prop where
  formed : WellFormed ctx.program s
  formed' : WellFormed ctx.program s'
  items : SameAsked asked s.openItems s'.openItems
  alike : ∀ (k : ItemKey) item, s.openItems[k]? = some item → asked item.element = true → Alike ctx s s' item
  recorded : ∀ (k : ItemKey) item, s.openItems[k]? = some item → asked item.element = false → Recorded ctx s item
  recorded' : ∀ (k : ItemKey) item, s'.openItems[k]? = some item → asked item.element = false → Recorded ctx s' item

theorem recorded_evaluated {ctx : Ctx} {s t : State} (made : Evaluated asked s t)
    (recorded : ∀ (k : ItemKey) item, s.openItems[k]? = some item → asked item.element = false → Recorded ctx s item) :
    ∀ (k : ItemKey) item, t.openItems[k]? = some item → asked item.element = false → Recorded ctx t item := fun k item found other => by
  have at_ := made.other k
  rw [found] at at_
  have := (Option.filter_eq_some_iff.mp (at_.symm.trans (show Option.filter (fun x => !asked x.element) (some item) = some item by simp [Option.filter, other]))).1
  exact (recorded k item this other).evaluated made.kin

theorem Twinned.evaluated {ctx : Ctx} {s s' t t' : State} (twinned : Twinned ctx asked s s') (made : Evaluated asked s t) (made' : Evaluated asked s' t')
    (formed : WellFormed ctx.program t) (formed' : WellFormed ctx.program t') (items : SameAsked asked t.openItems t'.openItems) :
    Twinned ctx asked t t' where
  formed := formed
  formed' := formed'
  items := items
  alike k item found held :=
    let ⟨was, at_, seat⟩ := made.seats k item found
    (twinned.alike k was at_ (seat.element ▸ held)).evaluated made.kin made'.kin seat
  recorded := recorded_evaluated made twinned.recorded
  recorded' := recorded_evaluated made' twinned.recorded'

theorem Twinned.symm {ctx : Ctx} {s s' : State} (twinned : Twinned ctx asked s s') : Twinned ctx asked s' s where
  formed := twinned.formed'
  formed' := twinned.formed
  items k := (twinned.items k).symm
  alike k item found held := by
    have at_ := twinned.items k
    rw [found] at at_
    have alike := twinned.alike k item (Option.filter_eq_some_iff.mp (at_.symm.trans (show Option.filter (asked ·.element) (some item) = some item by simp [Option.filter, held]))).1 held
    exact ⟨alike.home.symm, alike.depth.symm, fun owner => by rw [alike.home]; exact (alike.subtree owner).symm, fun trigger conditioned => (alike.reads trigger conditioned).symm⟩
  recorded := twinned.recorded'
  recorded' := twinned.recorded

theorem offer_some {ctx : Ctx} {s : State} {write : WriteEvent} {item : OpenItem} {p : OpenItem × ConditionTrigger}
    (made : offer ctx s write item = some p) : p.1 = item ∧ itemCondition? ctx item = some p.2 := by
  unfold offer at made
  obtain ⟨trigger, conditioned, chosen⟩ := Option.bind_eq_some_iff.mp made
  split at chosen
  · cases chosen; exact ⟨rfl, conditioned⟩
  · cases chosen

theorem offer_alike {ctx : Ctx} {s s' : State} {item : OpenItem} (alike : Alike ctx s s' item) (write : WriteEvent) :
    offer ctx s' write item = offer ctx s write item := by
  simp only [offer, alike.home, alike.subtree]

/-- The candidates in a strict order: their items' keys'. -/
theorem candidates_sorted {ctx : Ctx} {s : State} (formed : WellFormed ctx.program s) (write : WriteEvent) :
    (writeCandidates ctx s write).Pairwise fun a b => compare a.1.id b.1.id = .lt := by
  rw [Laws.Subscriptions.offered_eq ctx formed]
  refine List.pairwise_filterMap.mpr ((Laws.Hooks.itemList_sorted formed.distinct.items).imp fun {a b} lt x inX y inY => ?_)
  rw [(offer_some inX).1, (offer_some inY).1]; exact lt

theorem candidates_asked {ctx : Ctx} {s : State} (formed : WellFormed ctx.program s) (write : WriteEvent) :
    (writeCandidates ctx s write).filter (asked ·.1.element) =
      (itemList (s.openItems.filter fun _ item => asked item.element)).filterMap (offer ctx s write) := by
  rw [Laws.Subscriptions.offered_eq ctx formed, itemList_def, itemList_def, Std.ExtTreeMap.toList_filter, List.filterMap_map, List.filterMap_map]
  generalize s.openItems.toList = entries
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    rw [List.filterMap_cons, List.filter_cons]
    dsimp only [Function.comp]
    cases held : asked entry.2.element with
    | true =>
      simp only [ite_true, List.filterMap_cons, Function.comp]
      cases made : offer ctx s write entry.2 with
      | none => exact ih
      | some p => rw [List.filter_cons_of_pos (by rw [(offer_some made).1]; exact held), ih]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      cases made : offer ctx s write entry.2 with
      | none => exact ih
      | some p => rw [List.filter_cons_of_neg (by rw [(offer_some made).1, held]; simp), ih]

theorem offerLe_trans (ctx : Ctx) [Std.TransCmp ctx.issuerOrder] (s : State) (a b c : OpenItem × ConditionTrigger) (ab : offerLe ctx s a b) (bc : offerLe ctx s b c) :
    offerLe ctx s a c := by
  simp only [offerLe, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at ab bc ⊢
  rcases ab with ab | ⟨ab, pab⟩ <;> rcases bc with bc | ⟨bc, pbc⟩
  · exact .inl (Nat.lt_trans ab bc)
  · exact .inl (bc ▸ ab)
  · exact .inl (ab ▸ bc)
  · refine .inr ⟨ab.trans bc, ?_⟩
    rw [Laws.Hooks.positionLe_eq] at pab pbc ⊢; exact notAfter_trans pab pbc

theorem offerLe_total (ctx : Ctx) [Std.TransCmp ctx.issuerOrder] (s : State) (a b : OpenItem × ConditionTrigger) :
    (offerLe ctx s a b || offerLe ctx s b a) = true := by
  simp only [offerLe, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
  have := notAfter_total (units := ctx.issuerOrder) a.1.position b.1.position
  rw [← Laws.Hooks.positionLe_eq] at this
  rcases Nat.lt_trichotomy (depth s a.1) (depth s b.1) with lt | eq | gt
  · exact .inl (.inl lt)
  · rcases this with le | le
    · exact .inl (.inr ⟨eq, le⟩)
    · exact .inr (.inr ⟨eq.symm, le⟩)
  · exact .inr (.inl gt)

/-- **Both states evaluate the same asked items in the same order.** -/
theorem ordered_asked {ctx : Ctx} [Std.TransCmp ctx.issuerOrder] {s s' : State} (twinned : Twinned ctx asked s s') (write : WriteEvent) :
    ((writeCandidates ctx s write).mergeSort (offerLe ctx s)).filter (asked ·.1.element) =
      ((writeCandidates ctx s' write).mergeSort (offerLe ctx s')).filter (asked ·.1.element) := by
  have irrefl : ∀ a : OpenItem × ConditionTrigger, ¬ compare a.1.id a.1.id = .lt := fun a => by simp [Std.ReflCmp.compare_self]
  have asymm : ∀ a b : OpenItem × ConditionTrigger, compare a.1.id b.1.id = .lt → ¬ compare b.1.id a.1.id = .lt := fun a b ab ba => by
    rw [Std.OrientedCmp.eq_swap (cmp := compare), ab] at ba; cases ba
  rw [← Laws.Hooks.mergeSort_filter (offerLe_trans ctx s) (offerLe_total ctx s) irrefl asymm (candidates_sorted twinned.formed write),
    ← Laws.Hooks.mergeSort_filter (offerLe_trans ctx s') (offerLe_total ctx s') irrefl asymm (candidates_sorted twinned.formed' write)]
  have maps : (s'.openItems.filter fun _ item => asked item.element) = s.openItems.filter fun _ item => asked item.element :=
    Std.ExtTreeMap.ext_getElem? fun k => by rw [Std.ExtTreeMap.getElem?_filter', Std.ExtTreeMap.getElem?_filter']; exact twinned.items k
  have listed : ∀ item ∈ itemList (s.openItems.filter fun _ item => asked item.element), Alike ctx s s' item := fun item inside => by
    obtain ⟨member, held⟩ := (mem_itemList_filter twinned.formed.distinct.items).mp inside
    exact twinned.alike _ item ((mem_itemList_keyed twinned.formed.distinct.items).mp member) held
  have same : (writeCandidates ctx s' write).filter (asked ·.1.element) = (writeCandidates ctx s write).filter (asked ·.1.element) := by
    rw [candidates_asked twinned.formed', candidates_asked twinned.formed, maps]
    exact filterMap_same _ fun item inside => offer_alike (listed item inside) write
  have strict := (candidates_sorted twinned.formed write).filter (asked ·.1.element)
  rw [same]
  have seen : ∀ p ∈ (writeCandidates ctx s write).filter (asked ·.1.element), depth s' p.1 = depth s p.1 := fun p inside => by
    rw [candidates_asked twinned.formed] at inside
    obtain ⟨item, member, made⟩ := List.mem_filterMap.mp inside
    rw [(offer_some made).1]; exact (listed item member).depth
  have le_same : ∀ a ∈ (writeCandidates ctx s write).filter (asked ·.1.element), ∀ b ∈ (writeCandidates ctx s write).filter (asked ·.1.element),
      offerLe ctx s' a b = offerLe ctx s a b := fun a inA b inB => by simp only [offerLe, seen a inA, seen b inB]
  have refl : ∀ a, offerLe ctx s a a = true := fun a => by simpa using offerLe_total ctx s a a
  refine Laws.Step.eq_of_sorted (r := fun a b => offerLe ctx s a b ∧ (offerLe ctx s b a → compare a.1.id b.1.id = .lt))
    (fun a ⟨_, back⟩ => irrefl a (back (refl a))) (fun a b ⟨ab, ba⟩ ⟨ab', ba'⟩ => asymm a b (ba ab') (ba' ab))
    (Laws.Step.mergeSort_lex (offerLe_trans ctx s) (offerLe_total ctx s) irrefl strict)
    ((Laws.Step.mergeSort_lex (offerLe_trans ctx s') (offerLe_total ctx s') irrefl strict).imp_of_mem fun {a b} inA inB ⟨ab, ba⟩ => ?_)
    fun a => by simp only [List.mem_mergeSort]
  rw [le_same a (List.mem_mergeSort.mp inA) b (List.mem_mergeSort.mp inB)] at ab
  rw [le_same b (List.mem_mergeSort.mp inB) a (List.mem_mergeSort.mp inA)] at ba
  exact ⟨ab, ba⟩

/-- The evaluations of one write queue nothing. -/
theorem offerFold_signals {ctx : Ctx} : ∀ {offered : List (OpenItem × ConditionTrigger)} {s t : State} {fired fired' : List OpenItem},
    offered.foldlM (offerStep ctx) (s, fired) = .ok (t, fired') → t.batchSignals = s.batchSignals := by
  intro offered
  induction offered with
  | nil => intro s t fired fired' ran; cases ran; rfl
  | cons p rest ih =>
    intro s t fired fired' ran
    rw [List.foldlM_cons] at ran
    obtain ⟨⟨mid, between⟩, one, ran⟩ := Laws.Step.bind_ok ran
    refine (ih ran).trans ?_
    unfold offerStep at one
    obtain ⟨⟨evaluated, fires⟩, evaluation, one⟩ := Laws.Step.bind_ok one
    cases one
    unfold evaluateItem at evaluation
    simp only [bind, Except.bind] at evaluation
    repeat' split at evaluation
    all_goals cases evaluation
    all_goals first | rfl | simp only [rekindItem_eq]

end Scan

end Kernel.Proofs.Concurrency.Equal
