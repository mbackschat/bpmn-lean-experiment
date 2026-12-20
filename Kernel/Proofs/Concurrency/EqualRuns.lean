module

public import Kernel.Proofs.Concurrency.EqualFires
public import Kernel.Proofs.Concurrency.EqualUnits
public import Kernel.Proofs.Concurrency.Paired
import all Kernel.State

/-! # Spike: runs of more than one unit

What a unit queues lies in the unit of work its own element lies in, since the law's walk is closed under what an element goes
on to and what it resumes (`next_walked`, `resumed_walked`). So no effect covers descendants: an item's cover is where it lies
in the walk, which no step changes, and a one-step effect is told from it at the state the item runs in
(`apart'_enabled_of`). Two runs then commute unit by unit (`runs_commute`). -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

variable {source source' : Option FlowSource}

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step
open Kernel.Laws.Hooks (Declared)

/-! ## The walk covers what a unit queues -/

/-- A walk goes on from an element it runs through to each element a token leaving it reaches. -/
theorem next_walked {program : Program} {unit : Laws.Flow.WorkUnit} {element next : Element} {chain : List ElementId}
    (ran : Laws.Flow.Walked program unit (.completes element) chain ∨
      (Laws.Flow.Walked program unit (.enters element) chain ∧ ¬ Laws.Flow.Stops unit.walk element))
    (goes : Laws.Flow.Continuing program element next) : Laws.Flow.Walked program unit (.enters next) chain := by
  have onward : Laws.Flow.OnwardAlong program unit.walk chain element (.enters next) chain := by
    cases chain with
    | nil => exact .blind (.next goes)
    | cons => exact .next goes
  rcases ran with completed | ⟨entered, runs⟩
  · exact .completes completed (.inl onward)
  · exact .enters entered (.inr (.inr ⟨runs, .inl onward⟩))

/-- A walk goes on from a Signal throw it runs through to every subscription the throw may resume. -/
theorem resumed_walked {program : Program} {unit : Laws.Flow.WorkUnit} {thrower : Element} {visit : Laws.Flow.Visit}
    (acts : Laws.Flow.Acts program unit thrower) (hears : Laws.Flow.SignalCaught program thrower visit) :
    Laws.Flow.Walked program unit visit [] := by
  rcases acts with ⟨_, completed⟩ | ⟨⟨_, entered⟩, runs⟩
  · exact .completes completed (.inr (.inl (.inr ⟨rfl, .signalled hears⟩)))
  · exact .enters entered (.inr (.inr ⟨runs, .inr (.inr ⟨rfl, .signalled hears⟩)⟩))

/-! ## The pairing reads a cover no step changes -/

open Kernel.Proofs.Concurrency.Ghost Kernel.Proofs.Concurrency.Paired in
/-- **The diamond's premise for every pair of active units enabled together, of any cover that tells of the one step the item
runs next** (`Paired.apart'_enabled` takes the cover to be the soundness of that step's effect at every account above the
item). `sound` is asked only of two items enabled together, at the branches they part at, so never of an account an item
lies in only as what started it. -/
theorem apart'_enabled_of {hooks : Hooks} {ctx : Ctx} {rule : Rule ctx.program} {cover : State → Laws.Flow.Account → Item → Prop}
    {bounded : State → Laws.Flow.Region → (Bridge.Place → Prop) → Prop} {effect : State → Item → Bridge.Effect}
    {log : Step.RunLog} {start : State} (steps : Steps hooks ctx cover rule log start) (law : Laws.Flow.Apart ctx.program)
    (started : StartHolds ctx cover rule start) (unordered : Unordered hooks ctx rule log start)
    (sound : ∀ d log' state g x y lx ly (a b : Branch ctx.program), Derived hooks ctx rule none log start (rule.start start) d log' state g →
      Together hooks ctx d state x y → g x lx → g y ly → Parts lx ly a b → ¬ a.Ordered b → cover state (a.against b) x →
      Bridge.Sound ctx.program (bounded state) (a.against b) (effect state x))
    (exposed : ExposedPairs hooks ctx bounded effect rule log start) {d : Option UnitKey} {log' : Step.RunLog} {state : State}
    (reach : Concurrency.Reaches hooks ctx none log start d log' state) {x y : Item} (together : Together hooks ctx d state x y)
    (activeX : Active state x) (activeY : Active state y) : Bridge.Apart' (effect state x) (effect state y) := by
  obtain ⟨g, derived⟩ := derived_of_reaches (rule := rule) reach (rule.start start)
  obtain ⟨parting⟩ := (holds_derived steps started derived).parted x y activeX activeY together.1
  have free := unordered _ _ _ _ _ _ _ _ _ _ derived together parting.inLeft parting.inRight parting.parts
  have free' := parting.parts.sibling.unordered free
  have forth := exposed _ _ _ _ _ _ _ _ _ _ derived together.1 activeX activeY parting.inLeft parting.inRight parting.parts free
  have back := exposed _ _ _ _ _ _ _ _ _ _ derived (Ne.symm together.1) activeY activeX parting.inRight parting.inLeft parting.parts.symm free'
  have one := sound _ _ _ _ _ _ _ _ _ _ derived together parting.inLeft parting.inRight parting.parts free parting.coverLeft
  have two := sound _ _ _ _ _ _ _ _ _ _ derived ⟨Ne.symm together.1, together.2.2, together.2.1⟩ parting.inRight parting.inLeft parting.parts.symm free' parting.coverRight
  rcases parting.paired free with forward | backward
  · exact Bridge.apart'_of_concurrent law forward one two forth back
  · exact (Bridge.apart'_of_concurrent law backward two one back forth).symm

/-! ## Two runs -/

section Runs

variable {σ α : Type} {step : α → σ → σ → Prop} {good : σ → Prop}

/-- A run of units, each of `mine` where it runs. -/
inductive Run (step : α → σ → σ → Prop) (mine : σ → α → Prop) : σ → List α → σ → Prop where
  | nil {s} : Run step mine s [] s
  | cons {s m t a as} : mine s a → step a s m → Run step mine m as t → Run step mine s (a :: as) t

/-- A unit of the one kind and a unit of the other commute wherever both stand, and each stands after the other. -/
def Commute (step : α → σ → σ → Prop) (good : σ → Prop) (mine theirs : σ → α → Prop) : Prop :=
  ∀ s t t' a b, good s → mine s a → theirs s b → step a s t → step b s t' → theirs t b ∧ mine t' a ∧ ∃ x, step b t x ∧ step a t' x

/-- A unit of the kind leaves what holds between units. -/
def Keeps (step : α → σ → σ → Prop) (good : σ → Prop) (mine : σ → α → Prop) : Prop := ∀ s t a, good s → mine s a → step a s t → good t

theorem strip {mine theirs : σ → α → Prop} (commute : Commute step good mine theirs) (keeps : Keeps step good mine) {s t : σ} {as : List α}
    (run : Run step mine s as t) : ∀ {b t'}, good s → theirs s b → step b s t' → ∃ x, step b t x ∧ Run step mine t' as x ∧ theirs t b := by
  induction run with
  | nil => exact fun _ stands ran => ⟨_, ran, .nil, stands⟩
  | cons first ran rest ih =>
    intro b t' good_ stands ran'
    obtain ⟨standsM, first', x, one, two⟩ := commute _ _ _ _ _ good_ first stands ran ran'
    obtain ⟨y, last, rest', standsT⟩ := ih (keeps _ _ _ good_ first ran) standsM one
    exact ⟨y, last, .cons first' two rest', standsT⟩

/-- **Two runs whose units commute pairwise commute**, however many units each queues on its way. -/
theorem runs_commute {mine theirs : σ → α → Prop} (commute : Commute step good mine theirs) (keeps : Keeps step good mine)
    (keeps' : Keeps step good theirs) {s t' : σ} {bs : List α} (run' : Run step theirs s bs t') :
    ∀ {t as}, good s → Run step mine s as t → ∃ x, Run step theirs t bs x ∧ Run step mine t' as x := by
  induction run' with
  | nil => exact fun _ run => ⟨_, .nil, run⟩
  | cons first ran _ ih =>
    intro t as good_ run
    obtain ⟨y, last, along, stands⟩ := strip commute keeps run good_ first ran
    obtain ⟨x, one, two⟩ := ih (keeps' _ _ _ good_ first ran) along
    exact ⟨x, .cons stands last one, two⟩

end Runs

/-! ## Keys -/

/-- `key` is of `root`'s unit or of one it queued, at any depth. -/
def Under (root key : UnitKey) : Prop := key.root = root.root ∧ root.path <:+ key.path

theorem Under.apart {a b key : UnitKey} (one : Under a key) (two : Under b key) : Under a b ∨ Under b a := by
  rcases List.suffix_or_suffix_of_suffix one.2 two.2 with h | h
  · exact .inl ⟨two.1.symm.trans one.1, h⟩
  · exact .inr ⟨one.1.symm.trans two.1, h⟩

/-! ## The units one account covers, for the constructs proved -/

/-- An item lies in a unit of work: its token leads to an element the walk enters, or a throw the walk runs queued the firing. The
only clause of the state is one unit's own: what waits stands. -/
inductive Lies (ctx : Ctx) (unit : Laws.Flow.WorkUnit) (s : State) : Enabled → UnitKey → Prop where
  | throws {p : UnitKey} {i : Nat} {f : FlowId} {source : Option FlowSource} {σ : ScopeOccurrenceId} {d : ElementId} {header : Header} {payload : EventPayload} {record : SignalThrow}
      {out : FlowId} {chain : List ElementId} {type_ : String} : PlainThrow ctx f d header payload record out →
      Laws.Flow.Walked ctx.program unit (.enters (.event header payload)) chain → ¬ Laws.Flow.Stops unit.walk (.event header payload) →
      ctx.program.sourceType? d = some type_ → s.queuedTokens[p.tokenUnit i]? = some (.flow f σ source) → Lies ctx unit s (.token (p.tokenUnit i) (.flow f σ source)) (p.tokenUnit i)
  | catches {p : UnitKey} {i : Nat} {g : FlowId} {source' : Option FlowSource} {τ : ScopeOccurrenceId} {e : ElementId} {header : Header} {payload : EventPayload} {subscription : Subscription}
      {chain : List ElementId} {type_ : String} : PlainCatch ctx g e header payload subscription →
      Laws.Flow.Walked ctx.program unit (.enters (.event header payload)) chain → ctx.program.sourceType? e = some type_ →
      s.queuedTokens[p.tokenUnit i]? = some (.flow g τ source') → Lies ctx unit s (.token (p.tokenUnit i) (.flow g τ source')) (p.tokenUnit i)
  | fires {p batch : UnitKey} {i : Nat} {item : OpenItem} {occurrence : Occurrence} {firing : SignalFiring} {header : Header} {payload : EventPayload}
      {subscription : Subscription} {out : FlowId} {thrower : Element} {type_ : String} : PlainFire ctx item occurrence firing header payload subscription out →
      Laws.Flow.Acts ctx.program unit thrower → Laws.Flow.SignalCaught ctx.program thrower (.completes (.event header payload)) →
      ctx.program.sourceType? item.element = some type_ → Addressed ctx.program item → Absorbs ctx (p.signalUnit i) → Waiting item occurrence s →
      s.queuedSignals[p.signalUnit i]? = some (.fire item.id (.signal firing)) →
      Lies ctx unit s (.signal (p.signalUnit i) (.fire item.id (.signal firing)) batch) (p.signalUnit i)

/-- What an item that lies in a unit of work owes at a state it runs in: one effect, told of its own step and sound against the
account the item lies in. -/
structure Owes (ctx : Ctx) (unit : Laws.Flow.WorkUnit) (s : State) (work : Enabled) (key : UnitKey) (effect : Bridge.Effect) : Prop where
  keyed : Keyed work key
  shaped : Shaped work
  stands : Stands work s
  owed : Owed Registry.hooks ctx work key s effect False
  sound : ∀ {bounded}, Bridge.Sound ctx.program bounded (unit.account ctx.program) effect
  still : ∀ removed, ¬ effect.removes removed

theorem Owes.reaches {ctx : Ctx} {unit : Laws.Flow.WorkUnit} {s : State} {work : Enabled} {key : UnitKey} {effect : Bridge.Effect}
    (owes : Owes ctx unit s work key effect) : ¬ ∃ base, Reaches ctx.program s effect base := fun ⟨_, _, _, _, _, removes, _⟩ => owes.still _ removes

variable {ctx : Ctx}

theorem throw_owes (declared : Declared ctx) (unmarked : Unmarked ctx.program) (unoffered : Unoffered Registry.hooks ctx) (silent : Unlistened ctx) {unit : Laws.Flow.WorkUnit} {s t : State}
    (at_ : Settled ctx.program s) {p : UnitKey} {i : Nat} {f : FlowId} {σ : ScopeOccurrenceId} {d : ElementId} {header : Header} {payload : EventPayload}
    {record : SignalThrow} {out : FlowId} (plain : PlainThrow ctx f d header payload record out) {chain : List ElementId}
    (walked : Laws.Flow.Walked ctx.program unit (.enters (.event header payload)) chain) (runs : ¬ Laws.Flow.Stops unit.walk (.event header payload))
    {type_ : String} (typed : ctx.program.sourceType? d = some type_) (queued : s.queuedTokens[p.tokenUnit i]? = some (.flow f σ source))
    (ran : unitRun Registry.hooks ctx (.token (p.tokenUnit i) (.flow f σ source)) s = .ok t) :
    Owes ctx unit s (.token (p.tokenUnit i) (.flow f σ source)) (p.tokenUnit i) (throwEffect ctx σ d (beginReads ctx.program (.event header payload)) record s) := by
  rw [unitRun_token] at ran
  obtain ⟨fresh, unseeded⟩ := ran_fresh ran
  exact { keyed := rfl, shaped := shaped_token _ _ _, stands := queued, still := fun _ h => h, sound := throw_sound plain.role walked runs _ _ _
          owed := throw_owed declared unmarked unoffered unseeded (absorbs_token ctx _ _) plain typed at_ fresh (queued_stands at_.formed queued) silent }

theorem catch_owes (declared : Declared ctx) (unmarked : Unmarked ctx.program) (unoffered : Unoffered Registry.hooks ctx) (silent : Unlistened ctx) {unit : Laws.Flow.WorkUnit} {s t : State}
    (at_ : Settled ctx.program s) {p : UnitKey} {i : Nat} {g : FlowId} {τ : ScopeOccurrenceId} {e : ElementId} {header : Header} {payload : EventPayload}
    {subscription : Subscription} (plain : PlainCatch ctx g e header payload subscription) {chain : List ElementId}
    (walked : Laws.Flow.Walked ctx.program unit (.enters (.event header payload)) chain) {type_ : String} (typed : ctx.program.sourceType? e = some type_)
    (queued : s.queuedTokens[p.tokenUnit i]? = some (.flow g τ source')) (ran : unitRun Registry.hooks ctx (.token (p.tokenUnit i) (.flow g τ source')) s = .ok t) :
    Owes ctx unit s (.token (p.tokenUnit i) (.flow g τ source')) (p.tokenUnit i) (catchEffect τ e (armingReads subscription.trigger)) := by
  rw [unitRun_token] at ran
  obtain ⟨fresh, unseeded⟩ := ran_fresh ran
  have owed := catch_owed registered_binds tokenUnit_formed declared unmarked unoffered silent.silentAt unseeded plain typed at_ fresh queued
  obtain ⟨F, local_, told, seat, _, settles⟩ := owed.told
  exact { keyed := rfl, shaped := shaped_token _ _ _, stands := queued, still := fun _ h => h, sound := catch_sound plain.role walked (Laws.IL.element?_header plain.found) _
          owed := ⟨⟨F, local_, told, seat, False.elim, settles⟩, owed.fresh, False.elim⟩ }

theorem fire_owes (unmarked : Unmarked ctx.program) (unoffered : Unoffered Registry.hooks ctx) (silent : Unlistened ctx) {unit : Laws.Flow.WorkUnit} {s t : State}
    (at_ : Settled ctx.program s) {p batch : UnitKey} {i : Nat} {item : OpenItem} {occurrence : Occurrence} {firing : SignalFiring} {header : Header}
    {payload : EventPayload} {subscription : Subscription} {out : FlowId} (plain : PlainFire ctx item occurrence firing header payload subscription out)
    {thrower : Element} (acts : Laws.Flow.Acts ctx.program unit thrower)
    (hears : Laws.Flow.SignalCaught ctx.program thrower (.completes (.event header payload))) {type_ : String}
    (typed : ctx.program.sourceType? item.element = some type_) (addressed : Addressed ctx.program item) (absorbs : Absorbs ctx (p.signalUnit i))
    (waiting : Waiting item occurrence s) (queued : s.queuedSignals[p.signalUnit i]? = some (.fire item.id (.signal firing)))
    (ran : unitRun Registry.hooks ctx (.signal (p.signalUnit i) (.fire item.id (.signal firing)) batch) s = .ok t) :
    Owes ctx unit s (.signal (p.signalUnit i) (.fire item.id (.signal firing)) batch) (p.signalUnit i) (fireEffect ctx.program item occurrence) where
  keyed := rfl
  shaped := shaped_signal _ _ _ _
  stands := queued
  owed := fire_owed unmarked unoffered silent absorbs plain typed addressed at_ (signalRun_formed at_.formed at_.between queued ran).2 waiting queued
  sound := fire_sound acts hears plain.site (Laws.IL.element?_header plain.found)
  still _ h := h

/-- **Every item that lies in a unit of work owes itself to that unit's account**, whichever unit runs beside it. -/
theorem Lies.owes (declared : Declared ctx) (unmarked : Unmarked ctx.program) (unoffered : Unoffered Registry.hooks ctx) (silent : Unlistened ctx) {unit : Laws.Flow.WorkUnit} {s t : State}
    (at_ : Settled ctx.program s) {work : Enabled} {key : UnitKey} (lies : Lies ctx unit s work key) (ran : unitRun Registry.hooks ctx work s = .ok t) :
    ∃ effect, Owes ctx unit s work key effect ∧ ∀ {item occurrence}, Waiting item occurrence s → ∀ {i : Nat} {p batch : UnitKey} {firing : SignalFiring},
      work = .signal (p.signalUnit i) (.fire item.id (.signal firing)) batch → effect = fireEffect ctx.program item occurrence := by
  cases lies with
  | throws plain walked runs typed queued => exact ⟨_, throw_owes declared unmarked unoffered silent at_ plain walked runs typed queued ran, by
      intro _ _ _ _ _ _ _ same; exact Enabled.noConfusion same⟩
  | catches plain walked typed queued => exact ⟨_, catch_owes declared unmarked unoffered silent at_ plain walked typed queued ran, by
      intro _ _ _ _ _ _ _ same; exact Enabled.noConfusion same⟩
  | @fires p batch i item occurrence firing header payload subscription out thrower type_ plain acts hears typed addressed absorbs waiting queued =>
    refine ⟨_, fire_owes unmarked unoffered silent at_ plain acts hears typed addressed absorbs waiting queued ran, fun {other occurrence'} waiting' {_ _ _ _} same => ?_⟩
    have named : item.id = other.id := by injection same with _ same _; injection same
    obtain rfl := Option.some.inj ((named ▸ waiting.stands).symm.trans waiting'.stands)
    obtain rfl := Option.some.inj (waiting.record.symm.trans waiting'.record)
    rfl

/-- An item's unit leaves what holds between units. -/
theorem Lies.settles (declared : Declared ctx) (unmarked : Unmarked ctx.program) (unoffered : Unoffered Registry.hooks ctx) (silent : Unlistened ctx) {unit : Laws.Flow.WorkUnit} {s t : State}
    (at_ : Settled ctx.program s) {work : Enabled} {key : UnitKey} (lies : Lies ctx unit s work key) (ran : unitRun Registry.hooks ctx work s = .ok t) :
    Settled ctx.program t := by
  obtain ⟨_, owes, _⟩ := lies.owes declared unmarked unoffered silent at_ ran
  obtain ⟨_, _, _, _, _, settles⟩ := owes.owed.told
  exact settles at_ owes.stands (fun c _ => .refl c s) ran

/-- A unit leaves every cell its effect does not tell it writes. -/
theorem Owed.leaves {work : Enabled} {unit : UnitKey} {s t : State} {effect : Bridge.Effect} {beside : Prop} (at_ : Settled ctx.program s)
    (owed : Owed Registry.hooks ctx work unit s effect beside) (ran : unitRun Registry.hooks ctx work s = .ok t) {c : Cell}
    (unwritten : ¬ Wrote ctx.program unit s effect c) : c.Agree s t := by
  obtain ⟨F, local_, told, _⟩ := owed.told
  obtain ⟨_, _, kept⟩ := local_ s ⟨at_.toResting, fun base _ => .refl base s⟩ (fun c _ => .refl c s) _ () (lift_ok.mpr ran)
  exact ((kept c).2 fun writes => unwritten (told.writes c writes)).1

theorem Waiting.takes {program : Program} {item : OpenItem} {occurrence : Occurrence} {s : State} (waiting : Waiting item occurrence s)
    (formed : WellFormed program s) (addressed : Addressed program item) (site : item.site = .wait) :
    Takes program s (fireEffect program item occurrence) item occurrence where
  stands := waiting.stands
  record := waiting.record
  addressed := addressed
  hangs := ⟨_, .wait site, _, .wait site, rfl⟩
  alone := waiting.alone
  unowning := waiting.unowning
  placed := ⟨_, rfl, (waiting.lies formed).1⟩

/-- **A Signal throw leaves every open receiver as it stood**, so the firing it queues lies in the throw's own unit of work. -/
theorem throw_born (declared : Declared ctx) (unmarked : Unmarked ctx.program) (unoffered : Unoffered Registry.hooks ctx) (silent : Unlistened ctx) {unit : Laws.Flow.WorkUnit} {s t : State}
    (at_ : Settled ctx.program s) {p : UnitKey} {i : Nat} {f : FlowId} {σ : ScopeOccurrenceId} {d : ElementId} {header : Header} {payload : EventPayload}
    {record : SignalThrow} {out : FlowId} (throws : PlainThrow ctx f d header payload record out) {chain : List ElementId}
    (walked : Laws.Flow.Walked ctx.program unit (.enters (.event header payload)) chain) (runs : ¬ Laws.Flow.Stops unit.walk (.event header payload))
    {type_ : String} (typed : ctx.program.sourceType? d = some type_) (queued : s.queuedTokens[p.tokenUnit i]? = some (.flow f σ source))
    (ran : unitRun Registry.hooks ctx (.token (p.tokenUnit i) (.flow f σ source)) s = .ok t)
    {item : OpenItem} {occurrence : Occurrence} {firing : SignalFiring} {header' : Header} {payload' : EventPayload} {subscription : Subscription}
    {out' : FlowId} (fires : PlainFire ctx item occurrence firing header' payload' subscription out')
    (hears : Laws.Flow.SignalCaught ctx.program (.event header payload) (.completes (.event header' payload')))
    {type' : String} (typed' : ctx.program.sourceType? item.element = some type') (addressed : Addressed ctx.program item) (waiting : Waiting item occurrence s)
    {q batch : UnitKey} {j : Nat} (absorbs : Absorbs ctx (q.signalUnit j))
    (born : t.queuedSignals[q.signalUnit j]? = some (.fire item.id (.signal firing))) :
    Lies ctx unit t (.signal (q.signalUnit j) (.fire item.id (.signal firing)) batch) (q.signalUnit j) := by
  have lies : Lies ctx unit s _ _ := .throws throws walked runs typed queued
  obtain ⟨fresh, unseeded⟩ := ran_fresh (unitRun_token ▸ ran)
  have owed := throw_owed declared unmarked unoffered unseeded (absorbs_token ctx p i) throws typed at_ fresh (queued_stands at_.formed queued) silent (source := source)
  have untabled := untabled_of at_.formed (congrArg Prod.fst at_.running) fresh unseeded
  refine .fires fires (.inr ⟨⟨_, walked⟩, runs⟩) hears typed' addressed absorbs
    (waiting.kept at_.formed (lies.settles declared unmarked unoffered silent at_ ran).formed fun c held => owed.leaves at_ ran fun wrote => ?_) born
  cases wrote with
  | own owned => exact held_unowned at_.formed (waiting.takes at_.formed addressed fires.site) untabled held owned
  | binding _ _ writes => exact writes
  | opened _ _ opens _ => obtain ⟨_, _, opens⟩ := opens; exact opens
  | taken takes _ _ => obtain ⟨_, _, used⟩ := takes.hangs; cases used.1
  | closed takes _ => obtain ⟨_, _, used⟩ := takes.hangs; cases used.1
  | removed reaches _ _ _ => obtain ⟨_, _, _, _, removes, _⟩ := reaches; exact removes
  | ended removes _ _ _ _ => exact removes

/-- What an item reads of the state to lie in its unit of work, a unit of a concurrent account leaves. -/
theorem Lies.beside {unit unit' : Laws.Flow.WorkUnit}
    {s t t' : State} (at_ : Settled ctx.program s) {a b : Enabled} {u v : UnitKey} (lies : Lies ctx unit s a u) (distinct : u ≠ v)
    {own other : Bridge.Effect} (apart : Bridge.Apart' own other) (owes : Owes ctx unit s a u own) (owes' : Owes ctx unit' s b v other)
    (same : ∀ {item occurrence}, Waiting item occurrence s → ∀ {i : Nat} {p batch : UnitKey} {firing : SignalFiring}, a = .signal (p.signalUnit i) (.fire item.id (.signal firing)) batch →
      own = fireEffect ctx.program item occurrence)
    (ran : unitRun Registry.hooks ctx a s = .ok t) (ran' : unitRun Registry.hooks ctx b s = .ok t') (stands : Stands a t') : Lies ctx unit t' a u := by
  cases lies with
  | throws plain walked runs typed _ => exact .throws plain walked runs typed stands
  | catches plain walked typed _ => exact .catches plain walked typed stands
  | @fires p batch i item occurrence firing header payload subscription out thrower type_ plain acts hears typed addressed absorbs waiting queued =>
    obtain rfl := same waiting rfl
    have fresh := owes.owed.fresh ran
    have fresh' := owes'.owed.fresh ran'
    have issuing : s.issuing = .ofRoot .seed := congrArg Prod.fst at_.running
    have unrelated := stands_unrelated at_.formed distinct owes.keyed owes'.keyed owes.stands owes'.stands owes.shaped owes'.shaped fresh fresh'
    have formed' : WellFormed ctx.program t' := by
      obtain ⟨_, _, _, _, _, settles⟩ := owes'.owed.told
      exact (settles at_ owes'.stands (fun c _ => .refl c s) ran').formed
    refine .fires plain acts hears typed addressed absorbs (waiting.kept at_.formed formed' fun c held => owes'.owed.leaves at_ ran' fun wrote => ?_) stands
    have read : Read ctx.program (p.signalUnit i) s (fireEffect ctx.program item occurrence) c := .held (waiting.takes at_.formed addressed plain.site) held
    exact (told_apart at_.formed issuing unrelated fresh fresh' apart (F := ⟨Read ctx.program (p.signalUnit i) s _, fun _ => False⟩)
      (G := ⟨fun _ => False, Wrote ctx.program v s other⟩) ⟨fun _ => False.elim, fun _ reads => reads⟩ ⟨fun _ writes => writes, fun _ => False.elim⟩
      (fun reaches => (owes'.reaches reaches).elim) (fun reaches => (owes.reaches reaches).elim) (fun reaches => (owes.reaches reaches).elim)).2 c wrote
      (by rintro rfl; cases held) read

/-- Two items of two units of work the law holds concurrent commute, whatever the two run, and each stays in its unit of work. -/
theorem lies_commute (declared : Declared ctx) (law : Laws.Flow.Apart ctx.program) (unmarked : Unmarked ctx.program) (unoffered : Unoffered Registry.hooks ctx) (silent : Unlistened ctx)
    {mechanism : QueuingMechanism} {unit unit' : Laws.Flow.WorkUnit}
    (concurrent : Laws.Flow.Concurrent ctx.program mechanism (unit.account ctx.program) (unit'.account ctx.program)) {s t t' : State}
    (at_ : Settled ctx.program s) {a b : Enabled} {u v : UnitKey} (lies : Lies ctx unit s a u) (lies' : Lies ctx unit' s b v) (distinct : u ≠ v)
    (ran : unitRun Registry.hooks ctx a s = .ok t) (ran' : unitRun Registry.hooks ctx b s = .ok t') :
    Lies ctx unit' t b v ∧ Lies ctx unit t' a u ∧ ∃ x, unitRun Registry.hooks ctx b t = .ok x ∧ unitRun Registry.hooks ctx a t' = .ok x := by
  obtain ⟨own, owes, same⟩ := lies.owes declared unmarked unoffered silent at_ ran
  obtain ⟨other, owes', same'⟩ := lies'.owes declared unmarked unoffered silent at_ ran'
  have apart := Bridge.apart'_of_concurrent (bounded := fun _ _ => True) law concurrent owes.sound owes'.sound
    (fun _ removed _ _ removes => (owes.still _ removes).elim) (fun _ removed _ _ removes => (owes'.still _ removes).elim)
  obtain ⟨⟨stands', stands⟩, x, one, two⟩ := owed_commute at_ distinct owes.keyed owes'.keyed owes.shaped owes'.shaped owes.stands owes'.stands owes.owed owes'.owed
    (fun reaches => owes'.reaches reaches) (fun reaches => owes.reaches reaches) (fun reaches => (owes.reaches reaches).elim) apart ran ran'
  exact ⟨lies'.beside at_ distinct.symm apart.symm owes' owes @same' ran' ran stands', lies.beside at_ distinct apart owes owes' @same ran ran' stands, x, one, two⟩

/-- The units of one unit of work, from the item `root` was. -/
def Within (ctx : Ctx) (unit : Laws.Flow.WorkUnit) (root : UnitKey) (s : State) (item : Enabled × UnitKey) : Prop :=
  Lies ctx unit s item.1 item.2 ∧ Under root item.2

/-- **Two runs of two units of work the law holds concurrent commute**, of any length and with whatever each unit queues: the two
accounts cover every unit of either run where it lies in the walk, and each pair is told apart by the one step its two run. -/
theorem concurrent_runs_commute (declared : Declared ctx) (law : Laws.Flow.Apart ctx.program) (unmarked : Unmarked ctx.program) (unoffered : Unoffered Registry.hooks ctx) (silent : Unlistened ctx)
    {mechanism : QueuingMechanism} {unit unit' : Laws.Flow.WorkUnit}
    (concurrent : Laws.Flow.Concurrent ctx.program mechanism (unit.account ctx.program) (unit'.account ctx.program)) {root root' : UnitKey}
    (apart : ¬ Under root root' ∧ ¬ Under root' root) {s t t' : State} (at_ : Settled ctx.program s) {as bs : List (Enabled × UnitKey)}
    (run : Run (fun a s t => unitRun Registry.hooks ctx a.1 s = .ok t) (Within ctx unit root) s as t)
    (run' : Run (fun a s t => unitRun Registry.hooks ctx a.1 s = .ok t) (Within ctx unit' root') s bs t') :
    ∃ x, Run (fun a s t => unitRun Registry.hooks ctx a.1 s = .ok t) (Within ctx unit' root') t bs x ∧
      Run (fun a s t => unitRun Registry.hooks ctx a.1 s = .ok t) (Within ctx unit root) t' as x :=
  runs_commute (good := Settled ctx.program)
    (fun _ _ _ a b at_ mine theirs ran ran' => by
      obtain ⟨one, two, done⟩ := lies_commute declared law unmarked unoffered silent concurrent at_ mine.1 theirs.1
        (fun same => (mine.2.apart (same ▸ theirs.2)).elim apart.1 apart.2) ran ran'
      exact ⟨⟨one, theirs.2⟩, ⟨two, mine.2⟩, done⟩)
    (fun _ _ _ at_ mine ran => mine.1.settles declared unmarked unoffered silent at_ ran)
    (fun _ _ _ at_ theirs ran => theirs.1.settles declared unmarked unoffered silent at_ ran) run' at_ run

end Kernel.Proofs.Concurrency.Equal
