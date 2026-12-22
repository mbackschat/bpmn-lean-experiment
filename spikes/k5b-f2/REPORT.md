# K5b F2 calibration: host-placed `LiesIn`, the called boundary, and the Q4 gap inventory

Spike branch `spike/k5b-f2` at `a88d8c9dd715d038ee3d43c82f19b8eb3d33f348`, forked from `spike/k5b-final-checkpoint` (`97ee91ad07bf4923f91dc707c724d9836deb7a2e`). It is pushed to `archive.git`, and the archive ref reads the same SHA. Commits: `e718ad97` (repair, witness, controls), `0b0a1bf2` (boundary supplier), `9bdd8ce9` (reservation-field fill), `a88d8c9d` (called-root binding).

Changed: `Kernel/Laws/State/Nested.lean`, `Kernel/Proofs/Concurrency/Removal.lean` (consumer port), `spikes/k5b-q4/Q4Pair.lean` (consumer port of its checker), and new `spikes/k5b-f2/F2Nested.lean`, `spikes/k5b-f2/fixtures/{f2w,f2neg}.program.json`. No kernel executable module was edited. `git diff --check` is clean. Scratch (logs, mutants, probes, census output, transient census patch) is in `review-c/f2/`.

## 1. Verdict

- **The repair holds at F2's witness.** With boundaries placed by their host, `Nests` and `NestedInv` hold on the result of the real registered start step `Step.step Registry.hooks p none input` (the Step-owned relation, `admitHead` and continuation selection included). This is the same state at which the review's `Called.lean` refuted the old `Nests`.
- **One producer is proved.** `SubscriptionsOps.occur` keeps the repaired pair from its own premise. The proof is generic, and it is also applied at the witness to `QB`'s open item. A reservation-writing field (`subscribeConditional`) also fills, with one added premise. Its supplier is proved for boundary sites.
- **The controls discriminate.** Six injected mutants fail at their intended diagnostics. Proved refutations show that the old `root` case accepted a called process's boundary and that the new one rejects it. Wrong-process boundaries are rejected in the called root and in the root.
- **The census of the actual `LiesIn` delta is clean except for the shape change.** The only consumer is `Removal`, in K5b's lane, already ported and green. All 27 kernel importers built green, and so did the five spike importers. Q4Pair's checker needed a two-line port.
- **Two of Q4's recommendations do not survive:**
  - **`InnerOfStart` cannot be a `Nests` clause.** The generic begin proof `Laws.Step.beginScope_keeps` hands Scopes' `behaveSubProcess` hook only a tuple derived from `WellFormed` (`Admitted`, `BeginFrame.ready`). It is parametric in `inv`, so a `Nests` fact never reaches Scopes after the pop. The clause must sit beside `WellFormed`'s `innerPlaced` and ride the existing tuple. The census of that delta (D2) is in section 5.
  - **`occursIssued` belongs beside `scopesIssued` in `ReservationsClaimed` (D3), not in `Nests`.** As a `Nests` clause, every `Nests` writer lemma would need history growth (`ScopeGrows`).
- **No stop trigger fired:**
  - No premise of the repaired route needs another feature's producer fact. Every new premise is the producing feature's own fact, Step's, admission's or the IL's (section 6).
  - The repaired invariant was not falsified on any admitted state I tried. Two further adversarial probes found the relevant shapes refused by admission or not produced (section 7).
  - Measured time is about 25 minutes of a 2.5 h line.
- **Q4 re-estimate: about 26–74 h, center about 45 h.** The reviewer estimated 25–65 h and Q4 itself 17–48 h. The measured shares are small. The rise comes from the D2 transport, the `CalledBound` clause, the removal bridge's element-only domain and a slot-reading C1 clause (section 9).

## 2. The repair: old and new types

New definition (`Kernel/Laws/State/Nested.lean`), with `placeHeader?_of_element` and `ilParent_eq_placeHeader` beside it:

```lean
def placeHeader? (program : Program) (id : ElementId) : Option Header :=
  match program.element? id with
  | some element => some element.header
  | none => (program.boundary? id).map (·.1.header)
```

`LiesIn.root`, old:

```lean
| root : holder.element = none → ilParent program id = none →
    (∀ element, program.element? id = some element → program.processOf element.header = none) → LiesIn program holder id
```

`LiesIn.root`, new:

```lean
| root : holder.element = none → ilParent program id = none →
    (∀ header, placeHeader? program id = some header → program.processOf header = none) → LiesIn program holder id
```

`LiesIn.called`, old:

```lean
| called {call : ElementId} {callElement element : Element} {header : Header} {payload : ActivityPayload}
    {work : CallWork} {process bound : CalledProcess} : holder.calledInstance.isSome = true →
    holder.element = some call → program.element? call = some callElement →
    callElement.activity? = some (header, payload) → payload.work.call? = some work →
    program.element? id = some element → program.processOf element.header = some process →
    bound ∈ program.calledProcessFor program.options.calledElementResolution
      (program.caller callElement.header) work →
    bound.definition = process.definition → LiesIn program holder id
```

`LiesIn.called`, new:

```lean
| called {call : ElementId} {callElement : Element} {header host : Header} {payload : ActivityPayload}
    {work : CallWork} {process bound : CalledProcess} : holder.calledInstance.isSome = true →
    holder.element = some call → program.element? call = some callElement →
    callElement.activity? = some (header, payload) → payload.work.call? = some work →
    placeHeader? program id = some host → host.parent = none → program.processOf host = some process →
    program.calledProcessFor program.options.calledElementResolution (program.caller callElement.header) work =
      [bound] →
    bound.definition = process.definition → LiesIn program holder id
```

What changes, case by case:

| Case | Old | New |
|---|---|---|
| `root` | The process check was vacuous for every boundary, because `element?` is `none`. | The check reads the host's header. A boundary of a called process no longer lies in the root. |
| `called` | Rejected every boundary, which was F2. Accepted any depth of the bound process. Accepted any member of the candidate list. | Reads the host's header. Requires the host's level (`host.parent = none`), its process, and the actual binding: the singleton list that `Feature.Work.Call.calledProcess` returns `.ok` on. A boundary of another definition fails the definition equality. |
| `top`, `inside`, `self`, `PlacedIn`, `NestedKey`, `ScopePlaced` | – | Unchanged. |

Residual vacuity: an identifier the program declares neither still passes `root`'s process check, as before. Requiring `(placeHeader? program id).isSome` would close it, at a cost of one premise at the `root` constructors. Not adopted, because no `Nests` clause names an undeclared identifier as far as read.

Consumer port (`Removal.lean`):
- `covered_anchor` (two cases) and `covered_child` (one case) now obtain `host = element.header` from `placeHeader?_of_element` and membership from the singleton.
- `Covered` stays element-only (`known : element? id isSome`). See row R8 in section 8.

## 3. Hub census on the actual deltas

**The `LiesIn` repair, actual Kernel delta** (`node scripts/hub-census.ts --base 97ee91ad…`, `review-c/f2/census-delta.txt`):

```
Kernel.ElementId              26->27 (+1)  Laws/State:6->7
Kernel.Laws.State.LiesIn      -  -         ~ctor root,called
Kernel.Program                504->505 (+1)  Laws/State:10->11
hub-census: 2 types with new strict (i) consumers outside their owner family, 0 new obligation fields, 0 vacuity facts changed, 0 producers with changed fan-in, 0 State producers added, removed or reclassified, 1 types with a changed shape, 0 retyped record fields, 0 law theorems with changed premises
```

- The +1 sites are `placeHeader?`'s own definition.
- By hand, the consumers of `LiesIn`'s constructors (`grep` of `LiesIn`/`PlacedIn` outside `Nested.lean`):
  - `Removal.lean` destructures them, in three theorems. Ported, green.
  - `Laws/Step/Nested.lean` constructs only `.top` and uses `congr`. Unaffected.
  - `EqualBeside`/`EqualToken` use the types only. Unaffected.
  - `spikes/k5b-q4/Q4Pair.lean` constructs `.root`. Ported in two lines.
- Every consumer is in K5b's lane. **No hub.**

**Builds.**
- `Kernel.Laws.State.Nested` built alone first. Then all 27 transitive importers were built one target at a time, in dependency order. All returned rc=0 (`importers.log`, 02:16:09–02:17:02).
- Spike importers, each elaborated alone: `ScopesNested`, `MultiInstanceNested`, `NestedEnter` and `EndInstance` were green unchanged. `Q4Pair` failed at its `rootProcB` (`sp-Q4Pair.log`) and was green after the port (`sp-Q4Pair2.log`).

**Designs D2 and D3, censused as transient type deltas.** Each was applied in the clone, censused against `e718ad97`, then reverted with `git checkout` of the six literal paths. It was never built or committed. The patch is `review-c/f2/census-d2d3.patch`, the output `census-d2d3.txt`.
- **D3:** `ReservationsClaimed.occursIssued`, and the `occursIssued` premise dropped from `enter_nests`, `enterScope_nests` and `enterCalled_nests`.
- **D2:**
  - `InnerStartOf`/`InnerStarted` defs, and `WellFormed.innerStarted`.
  - A conjunct `InnerStartOf ctx.program occurrence.element found.element` added to every inner tuple (16 sites in 4 files) and to `BodyPhases.begin`'s conclusion.

```
Kernel.Laws.Scopes.Entered            body
Kernel.Laws.Scopes.ScopesOps          ~field clear
Kernel.Laws.State.ReservationsClaimed +field occursIssued
Kernel.Laws.State.WellFormed          +field innerStarted
Kernel.Laws.Step.BodyPhases           ~field begin
Kernel.Laws.Step.HookContract         ~field enterSubProcess,behaveSubProcess
# fan-in delta: occur 11->12 (+1) Laws.State.ReservationsClaimed.occursIssued
# premise delta (theorem, changed binders, callers):
Laws.Scopes.behaveSubProcess_keeps  ready   Proofs.Step.registered_contract_of
Laws.Scopes.disarm_ready            ready,result  Laws.Scopes.withdrawHost_keeps
Laws.Scopes.enterSubProcess_keeps   ready   Proofs.Step.registered_contract_of
Laws.Scopes.withdrawHost_keeps      ready,result  Laws.Scopes.enterSubProcess_keeps
Laws.State.clearInside_inner        ready   Proofs.Step.propagationOps,Proofs.Step.scopesOps
Laws.State.enter_nests              -occursIssued  Laws.State.enterCalled_nests,Laws.State.enterScope_nests
Laws.Step.beginScope_keeps          inner   Laws.Step.dispatch_keeps,Laws.Step.releaseHeld_keeps
Laws.Step.dispatch_keeps            inner   Laws.Step.begin_keeps
hub-census: 1 types with new strict (i) consumers outside their owner family, 0 new obligation fields, 0 vacuity facts changed, 1 producers with changed fan-in, 0 State producers added, removed or reclassified, 6 types with a changed shape, 4 retyped record fields, 8 law theorems with changed premises
```

Further counts, by `grep`:
- `WellFormed` is constructed at 8 sites in 7 files. Each owes `innerStarted`.
- `scopesIssued` has 23 mentions in 15 files. That is the template `occursIssued` follows.
- `InnerPlaced`/`innerPlaced` has 35 mentions in 15 files.

## 4. Statements proved (`spikes/k5b-f2/F2Nested.lean`, namespace `K5bF2`)

| Theorem | Statement | Premises and owners |
|---|---|---|
| `ran` | `Step.step Registry.hooks p none input = .ok s` | Step (the registered start step, the real opening relation) |
| `admitted`, `scheduled` | `AdmissionRegistry.admit p = none`; `orderInvariant` | admission (`native_decide`) |
| `observed` | `QB`'s occurrence stands in `A`'s called root at `s` | witness |
| `NestsCheck.nests_of`, `lies_of`, `called_of` | a Bool checker of `NestedKey ∧ ScopePlaced`, with a `called` decider, is sound for every program and state | K5b (generic) |
| `NestsCheck.lies_complete`, `not_lies` | the `LiesIn` checker is also complete, so `false` refutes | K5b (generic) |
| **`nests_s`** | `Nests p s` | checker (`native_decide`) |
| `formed_s` | `WellFormed p s` | `Proofs.Step.registered_startIs … ran` (generic) |
| **`nestedInv_s`** | `Laws.Step.NestedInv p s` | the two above |
| **`occur_nests`** | for every program and state: `WellFormed ∧ Nests`, `item ∈ openItems`, `element = item.element` ⟹ `Nests (s.signal (.occur element item.scope …))` | `Owned.itemOccurrences` (State), `Nests.occurrences` (K5b). No other premise. |
| `occur_nestedInv` | the `SubscriptionsOps.occur` field for `NestedInv`, beside its `WellFormed` fill (`Proofs.Step.subscriptionsOps`) | the field's own premises |
| `qb_open`, **`qb_occur_keeps`** | at `s`, `QB`'s item is open, and any `occur QB item.scope …` keeps `Nests p` | applied at the witness |
| `boundary_lies`, **`boundary_placed`** | a boundary lies or is placed where its host's occurrence is, unless a holder keyed there is the host's own (`notSelf`) | IL: `boundary?`, `element? b = none`, `one` (ids unique: admission); `Laws.IL.processOf_top` |
| `openSubscription_nests` | `State.openSubscription` keeps `Nests` where `PlacedAt s scope element` | State writer law (K5b) |
| **`subscribeConditional_nestedInv`** | the `subscribeConditional` field for `NestedInv`, with the added premise `PlacedAt state scope element` | that premise is supplied by `boundary_placed` at boundary sites; start sites see row R3 |
| `CalledBound`, **`recorded_lies`**, `calledBound_of`, `calledBound_s` | the called root's recorded definition is its Call's IL binding; with it, a top-level child of the recorded process lies in the root; the clause holds at `s` | Work (`enterCalled`'s applier computed `calledProcess = .ok process`); IL |

## 5. Controls

**Proved refutations.** All are in the file and all are green.

| Theorem | What it shows |
|---|---|
| `old_called_rejects : ¬ LiesInOld p calledHolder qb` | F2's mechanism, with the old definition copied verbatim |
| `new_called_accepts : LiesIn p calledHolder qb` | the new definition accepts that pair |
| `old_root_accepts : LiesInOld p rootHolder qb` | **the old `root` over-acceptance**: a called process's boundary passes the root case vacuously |
| `new_root_rejects`, `new_root_rejects_placed` | the new definition rejects it, in `LiesIn` and in `PlacedIn` |
| `neg_shape` | `f2neg` adds `RW`/`RB` at the top level of a second called process `R`, and `TW`/`TB` at the root process's top level. `A` still binds `Q` alone. |
| `qb_accepted`, `rb_rejected`, `tb_rejected` | **wrong-process control**: the same called-root holder accepts `Q`'s boundary and rejects `R`'s and the root's |
| `tb_root`, `rb_root_rejected` | the root accepts its own boundary and rejects `R`'s |
| `old_rb_root_accepts` | the old definition accepted `R`'s boundary in the root |

**Injected mutants.** Each is a full copy with one statement changed, in `review-c/f2/neg/`. Each exits 1 at its primary diagnostic.

| Mutant | Change | Diagnostic |
|---|---|---|
| M1 | claims `LiesIn pneg calledHolder rb` | `native_decide … liesB pneg calledHolder rb = true is false` |
| M2 | claims `LiesIn p rootHolder qb` (the old over-acceptance) | `… liesB p rootHolder qb = true is false` |
| M3 | checker without the `called` case | `nests_s`: `… nestsB p s = true is false`. Downstream, `lies_complete` fails as expected. |
| M4 | claims the root boundary `TB` lies in the called root | `false` |
| M5 | claims `QB` is rejected | `false` |
| M6 | the called root records `R`'s definition (`rIsR` passes) | `calledBoundB pneg sBad = true is false` |

## 6. Manual supply check

| New premise or clause | Who supplies it | Another feature's producer fact? |
|---|---|---|
| `LiesIn.called` premises at a called root's first work (start begin) | Work's `invoke` applier: `calledProcess = .ok process` (singleton), `calledStart? process` ∈ `processChildren`; IL: parent none, `processOf` | no: Work + IL |
| `LiesIn.called` for work Subscriptions opens in a called root (`openStarts`, `.start` site through `declaredAt`, which reads the **recorded** definition) | `CalledBound` (new State clause) via `recorded_lies` (proved). `CalledBound`'s producer is `WorkOps.enterCalled`, whose applier holds the binding; its field premise must gain it. | no: Subscriptions consumes a State fact; Work fills it at its own field. Preservation across instance-slot writers is unmeasured. |
| Flow emits in a called root (sibling targets) | Flow + IL (same level, same process) | no, by reading |
| Boundary reservation or occurrence (`subscribe*` at `.boundary`, `PropagationOps.occur`, `jobOccur`) | `boundary_placed` (proved) needs three facts. (1) The boundary is of the host occurrence's element: Subscriptions' `openHost` applier iterates that element's envelope, so it is local, but **`Declares (.boundary _)` does not carry it today**. (2) IL id uniqueness (admission). (3) `notSelf`: a host lying in its own element's scope occurrence never subscribes. That holds by **Step**'s `opensBoundaries` (instances of a looping element open none) and **admission**'s `compensation.handlerBoundary` (probes in section 7). | no feature producer fact. Risk: `notSelf` may have to enter Subscriptions' `openBegun` contract field as a premise **supplied by Step**. That is a contract retype, to be censused. |
| `jobOccur`, `occur` | `Owned.itemOccurrences` (proved for `occur`; `jobOccur` has the same premises, by reading) | no |
| `occursIssued`, design D3 (11 census fields; producers are 4 hook fields) | `Subscriptions.occur`/`jobOccur`: `item.scope` stands (`Owned.itemScopes`), so `formed.issued.scopes` gives it. `Propagation.occur`: the host occurrence's scope stands. `Runs.occur`: `RunsOps.slotScopesIssued`, Compensation's own. `BodyPhases.reserve`: a pop, which removes. Commit: queues empty. Frames, Former and `Shrinks`: not producers. | no. As a `Nests` clause it would instead need `ScopeGrows` on every `Nests` writer lemma. |
| `InnerOfStart`, design D2, carried through enqueue, pop, entry and Scopes | Enqueue: `SubscriptionsOps.insideBegin`/`closeBegin`/`reopenBegin`; their applier (`Laws/Subscriptions.lean:1700–1743`) already holds `parent` (the start's parent is the ESP) but passes only `Linked`, which does not identify the start, so the field premise must change from `Linked` to the parent fact. With admission's `start.subProcessCombination` (one start per ESP, probe), `innerStart?` names the fired start. Pop: `admitted_signal` reads `WellFormed` (`Laws/State/Begin.lean:212,241`). Entry: `BodyPhases.begin` → `HookContract.enterSubProcess` premise and conclusion → `BeginFrame.ready` → Scopes. **As a `Nests` clause the chain breaks at entry.** `beginScope_keeps` is generic in `inv`. | no, once in `WellFormed`. As a Scopes premise it is Subscriptions' producer fact (form 4), the Q4 finding, which D2 cures. |
| D2 preservation | **close**: occurrences unchanged. **rearm** (`afterFiring`, `reopenBegin`): the new reservation is fresh, and the named old one keeps its element. **withdrawal** (`withdrawHost`/`Inside`/`Held`): removal, and the clause quantifies over standing occurrences. **absorption** (`beginOccurrence`'s kept/moved reservation): consumed by the inner begin; `ReservationsClaimed` apartness keeps any other queued begin from naming it. **deferred work** (`deferBegins`): Multi-Instance requests carry `inner = none`. **hold** (`heldStart`): cancels the reservation. **commit renaming**: queues empty, elements kept. All by reading, none proved. | – |
| `BeginPlaced` element half on ESP begins (7 Subscriptions fields, `Propagation.begin`) | the ESP lies where its start's item lies (the item's occurrence is placed `.below`), plus the parent fact | no: Subscriptions + IL |

## 7. Adversarial probes (TypeScript kernel at `b899a2e4`, scratch, `review-c/f2/*.mjs`/`.log`)

| Probe | Question | Result |
|---|---|---|
| `mib` | Is a looping task's boundary reserved in the instance scope? (`self` would break `LiesIn`.) | No. `XB`/`QB` sit in the outer or called root beside the body occurrence. Instance scopes hold only instances (`opensBoundaries` is false for a Multi-Instance envelope). The witness is refused by admission (`multiInstance.cardinality`), so it is synthetic, but the placement rule is Step's code. |
| `hb` | A compensation handler with a boundary? | Refused (`compensation.handlerBoundary`). In the refused run, `HB` is reserved in `H`'s context (`self`), where both the old and the new `Nests` fail. **Admission is load-bearing for `notSelf`.** |
| `esp2` | An ESP whose None start precedes its triggered start? | Refused (`start.subProcessCombination`). In the refused run, `startEvent?` subscribes `ES0` while `innerStart?` would begin `ES1`. **Admission is load-bearing for D2.** |

## 8. Complete gap inventory

**Count method.**
- `review-c/f2/writers.py` lists every field of every `structure` named `*Ops`, `*Phases`, `StateFacts` or `HookContract` under `Kernel/Laws` whose type text contains a writer of what `Nests` reads: `reserve`/`openSubscription`/`openInstanceJob`/`openInstanceAfterJob`/`openHandlerJob`, a `begin` signal, an `occur` signal, `enterScope`/`enterCalled`, `emit`/`deferBegins`, or `startReserved`/`beginOccurrence`.
- It finds **57 fields**: Subscriptions 21, Runs 7, BodyPhases 7, Work 5, Flow 4, Multi-Instance 4, Propagation 3, StateFacts 3, Scopes 2, PipelinePhases 1.
- It was cross-checked against the census fan-in field lists (`fanin-fields.txt`): `occur` 11, `begin` 32, `openSubscription` 16, `enterScope` 7, `enterCalled` 2, `reserve` 4, `startReserved` 8, `beginOccurrence` 6.
- Step's own 11 fields (BodyPhases, PipelinePhases, StateFacts) and `Continues.*` are already discharged generically in `Laws/Step/Nested.lean`, which is green on the repaired definition. That leaves **46 hook writer fields**.
- Status values below are **M** (measured in Lean), **R** (read) or **U** (unverified).

| # | Fields | Nests clause hit | Extra premise for the repaired `Nests` | Supplier | Status |
|---|---|---|---|---|---|
| R1 | Subscriptions `occur`, `jobOccur` | `occurs` | none | `Owned.itemOccurrences` | M (`occur`), R (`jobOccur`) |
| R2 | Subscriptions `subscribeTimer`/`Message`/`Signal`/`Conditional`, boundary site | `occurrences` (reservation) | `PlacedAt` | `boundary_placed`: the host-element link (Subscriptions; `Declares` too weak today) and `notSelf` (Step + admission) | M (`subscribeConditional` fill, supplier); R (`notSelf` route) |
| R3 | the same 4, `.start` site | `occurrences` | `PlacedAt` (`.below`) | `declaredAt` + `StartsUnder`; in a called root, `CalledBound` (`recorded_lies`) | M (`recorded_lies`); U (`declaredAt` → `LiesIn` lemma for root and inside, `CalledBound` preservation) |
| R4 | Subscriptions `follow`, `reopenComplete`, `reopenCancel`, `schedule`; Work `followTimeout`, `openTimeout`; Flow `openBefore`/`openAfter`/`openFinish` | `occurrences` | none: same element and scope as an existing item or occurrence | `Owned.itemOccurrences` / `Nests.occurrences` + `openSubscription_nests` | R |
| R5 | Subscriptions `insideBegin`, `closeBegin`, `reopenBegin` | `queued` (`BeginPlaced`) + D2 | parent fact for `Linked`; `InnerStarted` | Subscriptions applier (has `parent`); admission `start.subProcessCombination` | R; census of D2 M |
| R6 | Subscriptions `insideStand`, `bareBegin`, `closeCancelBegin`, `reopenCancelBegin`, `jobBegin`, `jobHandler`, `jobRelease` | `queued` | parent fact for ESP begins; job begins from their item | Subscriptions | R/U |
| R7 | Propagation `begin`, `occur`, `rollBack` | `queued`, `occurs`; `rollBack` stores a resume | IL placement for `begin` (an ESP caught in its scope); `boundary_placed` for `occur`; `rollBack`'s resume goes to C1 | Propagation + IL; Step + admission (`notSelf`) | R (Q4 13.2), M (supplier) |
| R8 | **removal consumers** (`Removal.Covered`, `removes_of_run`) | – | `Covered` and the bridge take `known : element? isSome`, so boundary places are outside the bridge's domain. A removal that withdraws a boundary reservation cannot be bridged today. | K5b lane: extend `Covered` through `placeHeader?` | U (new; possibly not needed if bridge callers never pass boundary places) |
| R9 | Scopes `begin`, `enter` | `queued`, `NestedKey` | `BeginPlaced` (`entered_placed`); `known`, `occursIssued` | Scopes; D3 | M in Q4 (element half); D2 for the reserved half |
| R10 | Multi-Instance `begin`, `defer`, `enter`, `stage` | `queued`, `NestedKey`, `occurrences` | `BeginPlaced` / `.self` | Multi-Instance | M in Q4 (`begin`, `defer`), R |
| R11 | Work `begin` (`CalledAnchor`), `enter`, `enterCalled` | `queued`, `NestedKey` | IL binding (replaces `CalledAnchor` for `Nests`); `CalledBound` fill at `enterCalled` | Work | M (`recorded_lies`), U (field changes) |
| R12 | Flow `emit` | `flows` | target lies where the source lies | Flow + IL | R |
| R13 | Runs `enter` (`RecordAnchor`), `occur` (`ResumedBy`) — **C1** | `NestedKey`, `occurs` | a placed pending record (entry) and a placed stored resume (resume), so a `Nests` clause over `slots.compensation` with frames on slot writers | Compensation (`retain`, `storeRun`, `startRun`, …) | U |
| R14 | Runs `begin`, `stand` | `queued`, `occurrences` | none (`.self` from the context's element premise) | Runs | R |
| R15 | Runs `store`, `entered`, `fresh`; Subscriptions `subscribed` | – | facts or slot writes only | – | R |
| R16 | the occurrence `open*` items (`openItem`: Subscriptions 4, Work 3, Propagation 1) | none (no reservation) | – | `Nests.same` | R |

## 9. Q4 re-estimate

**Measured rates** (wall clock, this agent; the `date` readings):

| Piece | Minutes |
|---|---|
| reading and orientation (review F2/F3, Q4, `Nested.lean`) | 3.3 (02:12:06–02:15:25) |
| design and edit of `LiesIn` plus the Removal port; `Nested` and `Removal` built | 0.4 |
| 27 kernel importers built one at a time | 0.9 (02:16:09–02:17:02) |
| witness: checker with `called` decider, soundness, `nests_s`, `formed_s`, `occur_nests`, `occur_nestedInv`, witness application (3 elaborations) | 2.0 (02:16:31–02:18:31) |
| controls, completeness lemma, M1–M5 | 1.4 |
| spike importers and Q4Pair port, commit, census | 1.1 |
| full census, fan-in lists, supply reading | 2.0 |
| probes `mib`, `hb` and their reading | 2.7 |
| `boundary_lies`/`boundary_placed` (4 elaborations) | 0.9 |
| D2/D3 transient census and revert | 2.8 |
| `esp2` probe, inventory script, Runs/Work/Propagation reading | 2.7 |
| `openSubscription_nests` + `subscribeConditional_nestedInv` (green first time) | 0.2 |
| `CalledBound`, `recorded_lies`, `calledBound_s`, M6 | 1.1 |
| **Total to green and inventoried** | **about 25** (02:12–02:37) |

Each `lake env lean` of the spike took 1–6 s. Each importer build took 0–9 s.

**What the rates transfer to.**
- They are assembly rates where the facts exist, as in Q4's 18 s per field: a field fill with a ready State writer law (0.1–0.2 min), a supplier lemma from IL facts (about 1 min), and a type repair whose consumers are in one lane (about 3 min including the port).
- They do **not** measure:
  - the D2 transport proofs (16 tuple sites, 8 `WellFormed` constructions, 4 retyped contract fields, 8 law theorems);
  - `CalledBound` preservation;
  - threading `notSelf` from Step;
  - the C1 slot clause;
  - the removal domain;
  - any applier-side supply proof.
- Scaling rule: measured items take the measured minutes × 5–30 for landing (review, applier threading, heavier records). Unmeasured items keep priors, raised where this spike found new scope.

| Sub-item | Q4 (h) | Now (h) | Basis |
|---|---:|---:|---|
| ghost `Steps`/`StartHolds`/`Unordered`/`ExposedPairs`, `Kept`, `EnabledUnrun`, trigger-less readiness, `NestedKey` kinds | 8–17.5 | 8–17.5 | unmeasured, unchanged |
| `NestedInv` mechanical fills (~172 fields) | 0.9–4.3 | 1–4.5 | Q4's 18 s per field and this spike's 0.1–0.2 min; ×1–5, plus State writer laws like `openSubscription_nests` (about 1 min each, about 5 missing) |
| `LiesIn` repair landing (this design; Laws-only, no TS pair) | 0–3 | 0.5–1.5 | measured about 3 min plus review |
| boundary placement (R2, R7 `occur`; host link in `Declares`; `notSelf` from Step) | – | 2–6 | supplier M; contract threading U |
| ESP begin parent premise (R5, R6: about 11 fields) | 0.3–1.3 | 1–3 | the applier holds the fact (R); field changes U |
| `InnerOfStart`, D2 | 1–2 | 3–8 | census M; transport proofs U |
| `occursIssued`, D3 | 1–2 | 1.5–4 | census M; mirrors `scopesIssued` (23 mentions) |
| `CalledBound` (R3, R11) | – | 1.5–4 | supplier and witness M; preservation U |
| removal bridge boundary domain (R8) | – | 1–3 | U; may be zero |
| C1 (R13, entry and resume; slot-reading clause) | 4–8 | 4–10 | U; raised for the frames on slot writers |
| Multi-Instance, Work, Flow, Scopes remainder (R9–R12) | 0.3–1.3 | 0.5–2 | Q4's measured points |
| `CalledOnce` | 1–6 | 1–6 | U |
| removal bridges, T56 widening | 1–4 | 1–4 | U |
| **Total** | **17–48** | **≈26–74 (center ≈45)** | |

The measured share is at most about 7 h of the high end. The rest is unmeasured, now with a defined scope. Q4's assumption that 8 fields were affected is replaced by the 46-field inventory above.

**Costliest next calibration:** D2's transport. Add `innerStarted` to `WellFormed`, fill the 8 constructions and the 16 tuple sites, and build. It crosses Step's contract, Scopes and Subscriptions. Disclose it to the owner before adoption (a proof that crosses features).

## 10. Hub judgment

- **The `LiesIn` repair is no hub.** It is a shape delta on a K5b-lane type, whose only consumer is K5b's `Removal`, already ported. There are no premise or obligation deltas (census above).
- **The repaired route needs no other feature's producer fact.**
  - Every new premise is the producing feature's own fact (Work's binding, Subscriptions' host and parent facts, Compensation's slots), or a State, Step, admission or IL fact.
- **Two design corrections to Q4:**
  - **`InnerOfStart` is not a `Nests` clause.** It must ride `WellFormed`'s inner tuple (D2). D2 is not a new kind of obligation: it adds one conjunct to a tuple the contract already carries. It does retype 4 contract fields and 8 law theorems across Step, Scopes and Subscriptions, so it is a cross-feature cost to price and disclose before delivery.
  - **`occursIssued` goes into `ReservationsClaimed` (D3).**
- **One open hub risk:** `notSelf` for boundary subscriptions. If Subscriptions cannot derive it from its own premises, Step must supply it on the `openBegun` contract field. That is a Step-supplied premise, a contract retype, to census when built.

## 11. Axioms

`#print axioms` (`e5.log`, `e8.log`, `e10.log`, `e11.log`):
- The generic theorems carry `[propext, Classical.choice, Quot.sound]` only: `occur_nests`, `occur_nestedInv`, `NestsCheck.lies_complete`, `boundary_lies`, `boundary_placed`, `openSubscription_nests`, `subscribeConditional_nestedInv`, `recorded_lies`.
- The witness theorems carry those three plus per-use `native_decide` axioms: `nests_s`, `nestedInv_s`, `qb_occur_keeps`, `calledBound_s`, the controls. The `native_decide` axioms come from `pair`, `s`, `nests_s`, `qb_open`, `calledBound_s` and the control checks.
- `formed_s` is generic (`registered_startIs`).
- There is no `sorryAx`, and `sorry` does not occur in the file.

## 12. Unverified, collected

- That the level requirement `host.parent = none` in `called` holds at every reachable called-root placement. It held at the witness and on every shape read (top-level elements, `.below` ESP starts, entered scopes, handler contexts of top-level work). Not proved generally.
- `notSelf`'s supply path, and whether `Declares (.boundary _)` can carry the host-element link from Subscriptions' applier.
- The `declaredAt` → `LiesIn` lemma for root and inside holders, and `CalledBound`'s preservation.
- D2's preservation claims (section 6). They were read, not proved.
- R8: whether any bridge caller passes a boundary place.
- `jobOccur`, R4 and R6 supplies were read, not filled.
