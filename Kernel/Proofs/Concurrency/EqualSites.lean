module

public import Kernel.Proofs.Concurrency.EqualStanding
public import Kernel.Proofs.Concurrency.EqualKept
public import Kernel.Laws.Step.SignalScope

/-! # Spike: the groups read off the state, and the derived fields of every unit

`GroupSites` made concrete: a group is named by the item that ends it, its scope occurrence read off that item's key
(`GroupScope`), what lies in it by the scope occurrence an item lies in (`itemScope`, a queued signal's by
`Laws.Step.signalScope?`), and the accounts that reach its end by the static walk from its end visit (`EndBound`). The
cover is read off the seat (`itemCover`). `kept_of` gives `Kept`, the fields every unit leaves as it was, from records
the hooks already fill: `lives`, `opens`, `covered`, `arrives` and `idles` proved; `spent`, `over` and `inside` taken as
premises, each named for the record that carries it. Nothing executable imports this module. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Laws.Flow Kernel.Proofs.Concurrency.Paired

/-- The scope occurrence an item lies in: an idle check's own, a queued signal's (`Laws.Step.signalScope?`), a queued
token's busy scope occurrence. -/
def itemScope (s : State) : Item → Option ScopeOccurrenceId
  | .idle scope => some scope
  | .signal key => (s.queuedSignals[key]?).bind Laws.Step.signalScope?
  | .token key => (s.queuedTokens[key]?).map Token.busyScope
  | .parked _ => none

/-- The scope occurrence whose interior the group ending in an item is, read off the item's key: an idle check's own, or
the one whose finish or readiness unit the key is (`UnitKey.finishUnit?`, `UnitKey.readyUnit?`). -/
def GroupScope : Item → ScopeOccurrenceId → Prop
  | .idle scope, τ => τ = scope
  | .signal key, τ => (∃ element ordinal, UnitKey.finishUnit? τ element ordinal = some key) ∨
      ∃ trigger ordinal, UnitKey.readyUnit? τ trigger ordinal = some key
  | .token _, _ => False
  | .parked _, _ => False

/-- The unit that ends the group has not run: the journal tells an idle scope occurrence whose check ran from one whose
check is still to run (`Step.conclude` journals every unit). -/
def EndUnrun (s : State) : Item → Prop
  | .idle scope => ∀ unit, UnitKey.idleUnit? scope = some unit → s.transitions.contains unit = false
  | .signal key => s.transitions.contains key = false
  | .token _ => True
  | .parked _ => True

/-- The visit that ends a group: an idle check's completion of its scope occurrence's element, a finish's completion of
the looping element, a readiness's entry of the throw whose run it readies. A readiness key without a trigger names no
element. -/
def EndVisit (program : Program) : Item → Visit → Prop
  | .idle scope, visit => ∃ segment element, scope.segments.head? = some segment ∧
      program.element? segment.element = some element ∧ visit = .completes element
  | .signal key, visit => (∃ τ id ordinal element, UnitKey.finishUnit? τ id ordinal = some key ∧
      program.element? id = some element ∧ visit = .completes element) ∨
      ∃ τ trigger ordinal element, UnitKey.readyUnit? τ (some trigger) ordinal = some key ∧
        program.element? trigger.element = some element ∧ visit = .enters element
  | .token _, _ => False
  | .parked _, _ => False

/-- One account lies within another, field by field. -/
structure AccountLe (small big : Account) : Prop where
  footprint : ∀ found, small.footprint found → big.footprint found
  withdraws : ∀ region, small.withdraws region → big.withdraws region
  opens : ∀ thing, small.opens thing → big.opens thing
  uses : ∀ used, small.uses used → big.uses used
  ends : ∀ thing, small.ends thing → big.ends thing
  exposed : ∀ id, small.exposed id → big.exposed id

/-- The accounts that reach the end of the group ending in `z`: those holding the account of the static walk from each
of its end visits. -/
def EndBound (program : Program) (walk : Walk) (z : Item) (account : Account) : Prop :=
  ∀ visit, EndVisit program z visit → AccountLe (({ walk, start := (· = visit) } : WorkUnit).account program) account

/-- **The groups, read off the state and the keys.** -/
def sites (program : Program) (walk : Walk) : GroupSites where
  open_ s z := Ends z ∧ (∃ τ, GroupScope z τ ∧ τ ∈ Laws.State.scopeIds s) ∧ EndUnrun s z
  within s x z := ∃ τ σ, itemScope s x = some τ ∧ GroupScope z σ ∧ Laws.State.Within s τ σ
  reaches account z := EndBound program walk z account

/-- **The cover, read off the seat**: a queued item's by the static bound of its seat, an idle check's by the accounts
that reach its end. -/
def itemCover (program : Program) (walk : Walk) (bound : QueueSeat → Account → Prop) (s : State) (account : Account)
    (y : Item) : Prop :=
  SeatCover bound s account y ∨ ∃ scope, y = .idle scope ∧ EndBound program walk y account

/-- What a unit leaves new: live after and not before, but a group's end whose group was open; or a group open after and
not before. -/
def NewItem (S : GroupSites) (s after : State) (y : Item) : Prop :=
  (Active after y ∧ ¬ Active s y ∧ ¬ (Ends y ∧ S.open_ s y)) ∨ (S.open_ after y ∧ ¬ S.open_ s y)

theorem idle_unseated {bound : QueueSeat → Account → Prop} {s : State} {account : Account} {scope : ScopeOccurrenceId}
    (seated : SeatCover bound s account (.idle scope)) : False := by
  obtain ⟨_, none_, _⟩ := seated
  cases none_

open Classical in
/-- **`Kept` from the records the hooks already fill**, for every unit kind: `lives` and `opens` by `NewItem`'s
definition, `covered` from the seats every registered hook keeps (`SeatsFrom`, `seatsFrom_contract`), `idles` and the
idle half of `arrives` by the cover's definition, the queued half of `arrives` from `endSeat`, a fact of the two static
bounds alone. Premises, each a record's consequence:
- `spent`: the unit's own take (`BodyAlongside.unqueue`/`untoken`), its journal entry (`Laws.Step.conclude_carries`) and
  no key queued twice (`QueuedFrom`, `Laws.Step.conclude_grows`);
- `over`: a queued signal is erased only by its own unit's take, and the hooks keep every queued signal (`Cleared`,
  `Left`, `Reserves`, `ItemsWithdrawn`);
- `inside`: nesting kept wherever the inner scope occurrence stands (`within_standing`) and a held item's scope
  occurrence kept (`SeatsFrom`). -/
theorem kept_of {ctx : Ctx} {walk : Walk} {bound : QueueSeat → Account → Prop} {unit : ClosureUnit} {s after : State}
    {p : Item} (seats : SeatsFrom s after)
    (endSeat : ∀ z seat account, Ends z → queueSeatOf after z = some seat → EndBound ctx.program walk z account →
      bound seat account)
    (spent : Active s p ∧ ¬ Active after p ∧ ¬ (sites ctx.program walk).open_ after p)
    (over : ∀ z, Active s z → ¬ Active after z → (¬ Ends z ∨ ∃ key, z = .signal key) → ¬ (sites ctx.program walk).open_ after z)
    (inside : ∀ x z, (standing (sites ctx.program walk) ctx unit.draining).Held after x →
      (standing (sites ctx.program walk) ctx unit.draining).Held after z → (sites ctx.program walk).within s x z →
        (sites ctx.program walk).within after x z) :
    Kept (ctx := ctx) (sites ctx.program walk) (itemCover ctx.program walk bound) unit s after p
      (NewItem (sites ctx.program walk) s after) where
  spent := spent
  lives y active := by
    by_cases was : Active s y
    · exact .inl was
    · by_cases ending : Ends y ∧ (sites ctx.program walk).open_ s y
      · exact .inr (.inl ending)
      · exact .inr (.inr (.inl ⟨active, was, ending⟩))
  opens z open_ := by
    by_cases was : (sites ctx.program walk).open_ s z
    · exact .inl was
    · exact .inr (.inr ⟨open_, was⟩)
  over := over
  covered y account _ live covered := by
    rcases covered with seated | ⟨scope, idle, reached⟩
    · exact .inl (seat_covered seats live seated)
    · exact .inr ⟨scope, idle, reached⟩
  arrives z account open_ live reached := by
    cases z with
    | idle scope => exact .inr ⟨scope, Eq.refl _, reached⟩
    | signal key =>
      obtain ⟨signal, queued⟩ := live
      exact .inl ⟨.signal signal, by simp [queueSeatOf, queued],
        endSeat _ _ account open_.1 (by simp [queueSeatOf, queued]) reached⟩
    | token key => exact (open_.1 : False).elim
    | parked occurrence => exact (open_.1 : False).elim
  inside := inside
  idles scope account covered := by
    rcases covered with seated | ⟨_, _, reached⟩
    · exact (idle_unseated seated).elim
    · exact reached

end Kernel.Proofs.Concurrency.Equal
