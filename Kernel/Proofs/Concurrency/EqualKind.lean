module

public import Kernel.Proofs.Concurrency.EqualComposed
public import Kernel.Proofs.Concurrency.EqualRuns
import all Kernel.State
import all Kernel.Step.Order

/-! # Spike: a unit kind the composition takes

The token that begins a catch Event, as the composition wants a kind (`UnitKind`): that its premises can be met, and what they cost
beyond what the unit owes already. A unit local wherever it may run fails where it reads what it read (`fails_where`), so the failure
half of locality is no law of its own. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step
open Kernel.Laws.Hooks (Declared)

/-- **A unit that is local at both states fails at both or at neither**: where it ran it would run from the other. -/
theorem fails_where {Holds : State → Prop} {run : State → Outcome} {F F' : Footprint} {s s' : State} (other : LocalAt Holds (lift run) F' s') (at_ : Holds s)
    (back : ∀ c, F'.reads c → F.reads c) (agree : ∀ c, F.reads c → c.Agree s s') (failed : (run s).toOption = none) : (run s').toOption = none := by
  cases ran : run s' with
  | error => rfl
  | ok t =>
    obtain ⟨_, ran', _⟩ := other s at_ (fun c reads => (agree c (back c reads)).symm) t () (lift_ok.mpr ran)
    rw [lift_ok.mp ran'] at failed
    cases failed

/-- What a unit's place holds, it holds wherever the place reads the same. -/
theorem Placed.back {s s' : State} {base : ScopeOccurrenceId} (agree : ∀ c, Placed s base c → c.Agree s s') {c : Cell} (placed : Placed s' base c) : Placed s base c := by
  have scopeAt : ∀ {x}, Above base x → s'.scopeMap[x]? = s.scopeMap[x]? := fun above => agree _ (.scope above)
  cases placed with
  | scope above => exact .scope above
  | instanceId => exact .instanceId
  | owner above held names => exact .owner above ((scopeAt above).symm.trans held) names
  | home above held names owns beyond =>
    have held' := (scopeAt above).symm.trans held
    have owner : s'.occurrenceMap[_]? = s.occurrenceMap[_]? := agree _ (.owner above held' names)
    exact .home above held' names (owner.symm.trans owns) beyond

variable {ctx : Ctx}

/-- The tokens that begin a catch Event and lie in the account: what the program says of the Event, and the one fact of the state, that
the token is queued. -/
def Catching (ctx : Ctx) : Cover := fun account s work key => ∃ parent index flow scope element header payload subscription type_,
  (PlainCatch ctx flow element header payload subscription ∧ ctx.program.sourceType? element = some type_) ∧
  (key = UnitKey.tokenUnit parent index ∧ work = .token key (.flow flow scope) ∧ s.queuedTokens[key]? = some (.flow flow scope)) ∧
  (∀ bounded, Bridge.Sound ctx.program bounded account (catchEffect scope element (armingReads subscription.trigger))) ∧
    account.exposed element

/-- **The catch is a kind.** Of the states it asks what every state between units holds, and that a queued unit has not run. -/
theorem catching_kind {inv : State → Prop} (fit : ∀ s, inv s → Fit ctx.program s) (declared : Declared ctx) (unmarked : Unmarked ctx.program)
    (unoffered : Unoffered Registry.hooks ctx) (nests : ∀ s, inv s → Nests ctx.program s)
    (unrun : ∀ s, inv s → ∀ (key : UnitKey) token, s.queuedTokens[key]? = some token → s.transitions.contains key = false ∧ key ≠ .ofRoot .seed)
    (kept : ∀ {s t key token}, inv s → s.queuedTokens[key]? = some token → unitRun Registry.hooks ctx (.token key token) s = .ok t → inv t) :
    UnitKind ctx inv (Catching ctx) where
  keyed := by rintro _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, ⟨rfl, rfl, _⟩, _⟩; rfl
  shaped := by rintro _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, ⟨rfl, rfl, _⟩, _⟩; exact shaped_token _ _ _
  ready := by rintro _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, ⟨rfl, rfl, queued⟩, _⟩; exact queued
  keeps := by rintro _ _ _ _ _ at_ ⟨_, _, _, _, _, _, _, _, _, _, ⟨rfl, rfl, queued⟩, _⟩ ran; exact kept at_ queued ran
  owes := by
    rintro account s _ _ at_ ⟨parent, index, flow, scope, element, header, payload, subscription, type_, ⟨plain, typed⟩, ⟨rfl, rfl, queued⟩, sound, exposed⟩
    have settled := (fit s at_).settled
    have stands := queued_stands settled.formed queued
    obtain ⟨fresh, unseeded⟩ := unrun s at_ _ _ queued
    have owed := catch_owed registered_binds tokenUnit_formed declared unmarked unoffered unseeded plain typed settled fresh queued
    have local_ := catch_local registered_binds declared unmarked unoffered unseeded plain typed settled.toResting fresh (stands_of settled.formed stands)
    have covered : ∀ {other}, Catching ctx other s (.token (parent.tokenUnit index) (.flow flow scope)) (parent.tokenUnit index) →
        (∀ bounded, Bridge.Sound ctx.program bounded other (catchEffect scope element (armingReads subscription.trigger))) ∧ other.exposed element := by
      rintro other ⟨_, _, _, _, _, _, _, _, _, ⟨plain', _⟩, ⟨_, same, _⟩, sound', exposed'⟩
      cases same
      obtain rfl := Option.some.inj (plain'.target.symm.trans plain.target)
      have events := Option.some.inj (plain'.found.symm.trans plain.found)
      cases events
      cases plain'.role.symm.trans plain.role
      exact ⟨sound', exposed'⟩
    refine ⟨catchEffect scope element (armingReads subscription.trigger), ⟨ReaderReads (parent.tokenUnit index) scope (armingReads subscription.trigger) s,
      ItemWrites (parent.tokenUnit index) (begunTask (parent.tokenUnit index) flow element scope) fun kind => Laws.Subscriptions.waitingAt ctx subscription scope s = .ok kind⟩, ?_⟩
    exact {
      local_ := by rw [unitRun_token]; exact local_.weaken fun _ keeping => keeping.1
      told := catch_told plain stands
      seat := .own .taken
      beside := catch_beside plain stands queued
      settles := fun at' stands' _ ran => catch_settled registered_binds tokenUnit_formed unmarked unoffered at' stands' plain typed (by rwa [unitRun_token] at ran)
      unrun := ⟨fresh, unseeded⟩
      confined := fun ran => owed.confined trivial ran
      sound := fun lies => (covered lies).1 _
      exposes := fun lies place places => by
        cases places
        obtain ⟨holder, held⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp stands)
        have member : holder ∈ s.scopes := by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, held⟩
        have same := settled.formed.distinct.scopesKeyed _ _ held
        exact ⟨element, (covered lies).2, by rw [plain.found]; rfl, holder, member, same,
          .inl ⟨rfl, (nests s at_).2.flows flow scope (mem_allQueuedTokens_of queued) element plain.target holder member same⟩⟩
      placed := ⟨_, rfl⟩
      again := fun {s'} at' agree => by
        have settled' := (fit s' at').settled
        have queued' : s'.queuedTokens[parent.tokenUnit index]? = some (.flow flow scope) := by
          have same : s'.queuedTokens[parent.tokenUnit index]? = s.queuedTokens[parent.tokenUnit index]? := agree _ (.own .taken) (by intro same; cases same)
          exact same.trans queued
        refine ⟨fun other lies => ?_, fun failed => ?_⟩
        · obtain ⟨sound', exposed'⟩ := covered lies
          exact ⟨_, _, _, _, _, _, _, _, _, ⟨plain, typed⟩, ⟨rfl, rfl, queued'⟩, sound', exposed'⟩
        · obtain ⟨fresh', _⟩ := unrun s' at' _ _ queued'
          have whole : ∀ c, ReaderReads (parent.tokenUnit index) scope (armingReads subscription.trigger) s c → c.Agree s s' := fun c reads => by
            by_cases running : c = .running
            · subst running; exact settled'.running.trans settled.running.symm
            · exact agree c reads running
          have there := catch_local registered_binds declared unmarked unoffered unseeded plain typed settled'.toResting fresh'
            (stands_of settled'.formed (queued_stands settled'.formed queued'))
          rw [unitRun_token] at failed ⊢
          refine fails_where (F := ⟨ReaderReads (parent.tokenUnit index) scope (armingReads subscription.trigger) s, fun _ => False⟩) there settled.toResting
            (fun c reads => ?_) whole failed
          cases reads with
          | own owned => exact .own owned
          | placed placed => exact .placed (placed.back fun c reads => whole c (.placed reads))
          | source reads => exact .source reads
      ends := fun ran => by
        rw [unitRun_token] at ran
        obtain ⟨_, _, kept⟩ := local_ s settled.toResting (fun c _ => .refl c s) _ () (lift_ok.mpr ran)
        exact .inl ((kept .status).2 fun writes => by cases writes with | own owned => cases owned).1 }

end Kernel.Proofs.Concurrency.Equal
