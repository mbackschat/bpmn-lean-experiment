# K5b Q3, footprint half: the draft's vocabulary on today's kernel (2026-12-23)

The modules `Equal*.lean` are the footprint draft's (`spike/k5b-final` and `spike/k5b-q3`), ported from branch `spike/k5b-q3` at `92a159902127600205201f406fdd112d5f53600f`. `Extra.lean` collects the lemmas the draft had added to the law modules and today's tree lacks; each returns to its owner when a proof lands.

What the port changed:

- `EqualIndex` no longer derives `Compact` from `WellFormed`. That the indexes keep no zero count and no empty entry is a premise where two orders are joined; it is a property of the index operations (`EqualCompact`) and needs no field in the state's invariant.
- `EqualSettled` drops `tokenUnit_formed`, which read the step relation's old form. Only the unit kinds' modules use it, which are not ported.

Compile in this order from the checkout's root, each with `LEAN_PATH=<folder> ./scripts/lake.sh env lean -o <folder>/<Module>.olean -i <folder>/<Module>.ilean spikes/k5b-footprint/<Module>.lean`: Extra, EqualLocal, EqualBound, EqualPair, EqualHook, EqualRead, EqualClimb, EqualScan, EqualIndex, EqualUnit, EqualNames, EqualWrite, EqualAt, Offer, EqualBegin, EqualTask, EqualWriter, EqualReader, EqualApart, EqualCompact, EqualSettled, EqualInside, EqualClear, EqualLeave, Contests, Offered, EqualEffect, Waking, Queues, Writes, Evaluates, Silent, Leaves, Opens, Priced, Hung, Hosted, Jobs, Caught, Own, Begins, Roots, Leads, Enters, Disarms, Scoped, Interrupts, Started, Completed, Raised, Parks, Thrown, Works, Calls, Returns, Loops, Instances, Counts, Cuts, Fires, Wipes, Breaks, Meets. The accuracy half in `spikes/k5b-resume` compiles first; `Contests` and what follows import it.

## Which hooks have their footprint proved (2026-12-24)

Each has one theorem named `<hook>_held` or alike: what the hook reads and writes and that it fails alike (`Runs`), that an effect tells all of it (`Told`), and that Flow's account covers the effect (`Bridge.Sound`).

- **Proved:** `written`, `completeScope`, `arriveStart`, `arriveLink`, `behaveSubProcess`, `writeOutputs`, `evaluateTaken`, `evaluateBegun`, `evaluateRoot` (`Roots`), `listen`, `take`, `cancelled`, `processListen`, `select`, `arriveGateway` (`Leaves`, a join's arrival in `Parks`), `outflow`, `openBegun`, `standBefore`, `openCatch`, `behaveCatch`, `enterEvent`, `enterActivity`, `leave`, `enterSubProcess` (`Scoped` for a token's begin, `Started` for a start's), `completed` (`Completed`), `raise` (`Raised`), `arriveThrow` (`Thrown`), `behaveActivity` (`Works`, and `Calls` for a Call's), `completeCall` (`Returns`), `completeBody`, `enterBody` (`Loops`), `behaveBody` (`Instances`), `instanceCompleted`, `instanceEnded` (`Counts`), `trigger` (`Fires` at a catch Event's wait and a gateway's arm, `Breaks` at a boundary, at an Event Sub-Process's start and at every site no queued firing resumes), `triggerActivity` (`Fires`: a queued firing never resumes a User Task's timeout). `openRoot` runs before any closure and needs none. `openTimers` opens nothing in an admitted program (`Silent`). `removeVariables` runs in one unit alone, the one a command queues as its only signal, so it is never one of a pair.
- **Outside stage one:** `compensate`, `compensationReady`, `handlerCompleted`, `handlerEnded`. No run of an admitted stage-one program calls them.
- **Need none, checked by their call sites:** `completeUserTask`, `updateUserTask`, `retryIncident`, `cancelIncidentProcess`, `setJobRetries`, `effectResult`, `competes`, `delivered`, `startsFired` and `startValues` run in the input's own first unit, which `Laws.Step.inputOpening` runs before the relation of `Agreement.GeneralAgrees` begins. `correlates` answers a population, outside any instance's closure. `construct`, `evaluate`, `catches`, `eventStart` and `opensArms` read no state.

Every hook has its three parts for one named effect. What a pair of units owes, and that a unit's whole step is the composition of its hooks, is not proved here (rows Q2 and Q4).

## What each theorem assumes of the state, and how that was checked

A hook's theorem is worth something only if its own effect meets what `Told` asks and if the state it runs in has the facts it starts from. Both were missing at first: `Told` was proved "for every effect with property P" beside `Bridge.Sound` for one named effect, nobody had shown that the named effect has P, and the facts had not been run. Closing that found six premises no reached state meets (2026-12-24).

| Asked | Why it fails | Now |
|---|---|---|
| Nothing waits at the host an Error is raised from | an External Task's work item still waits | `Raiser`: what waits there is the host's own work |
| Nothing but the level's starts waits inside a completing occurrence | a loop that ends early completes with its other instances standing | `retiringEffect` takes `early`: it removes what stands inside, which the account charges (`Laws.Flow.EarlyEnd`) |
| Every item in a cleared region has a subscription | a User Task's item has none | `Removable` asks only of items that have one |
| Nothing waits in the scope occurrence of an instance that completes | the start of its Event Sub-Process stands | `Solely` no longer says it; `Bare` does, and only a write asks for it, so only a begin |
| The first evaluation of a begun host reads only its conditions | the host may have been held, and then its release reads count | `evaluatingEffect` reads what the begin reads |
| An interruption's and a completion's effect go on with the host by `Mine` | the host's occurrence may own a scope occurrence, which `Mine` excludes | `Known`, `Unhosts` |

- **The effects meet the premises** (`Meets`): per hook, facts of the state give the named effect that all three parts hold of. The state facts have names there and beside the hooks (`Beginning`, `Retired`, `Raiser`, `Fresh`, `Removable`, `Around`, `Vacant`); the row that composes a unit owes them (Q2). An occurrence that begins and completes in one unit takes the union of two effects, and what covers both covers the union (`join_sound`).
- **The state facts hold where the hooks run** on every admitted program searched: a monitor evaluated them at every hook call of the kernel's 205 unit-test files and of 4,598 admitted random models (loops, Event Sub-Processes, boundaries and throwing Ends nested two deep; 46,793 inputs, half of them under a random order), 113 kinds of fact, none false. The same monitor finds the fourth row above, 108 times in 2,782 completions, when its fact is put back. That is a search, not a proof.
- **Not reached by any admitted program searched:** `completeBody` and `instanceEnded`. Their callers need an instance that ends by a raise, or a firing that removes the instance completing, and the options and listeners that lead there are refused under `orderInvariant`. Their theorems stand, and their state facts are unchecked there.
- **Outside stage one:** a Cancel End's raise. Its thrower is gone when the raise runs, so `Raiser` does not hold; Cancel compensates.

## Gaps the hooks found in the effect's vocabulary

The draft's effect named what a unit may do to state it made or that nobody else holds. Proving the hooks one by one found eleven things a unit does to state an earlier unit made. Each is a widening inside `EqualEffect.lean`, with the separation theorem reproved; none adds a field to the state, the IL or a law.

| Gap | Now | Owed by the composition (Q2) |
|---|---|---|
| A unit goes on with an occurrence an earlier unit issued | `Acting`, `Mine` | `claimed`: no two enabled units act on one occurrence |
| An instance of a loop binds variables in its own scope occurrence | `sole` | `solo`: no two enabled units share it |
| A completing occurrence ends boundaries an earlier unit armed | `Spends`, `Unhosts` | the boundary's item is armed on the occurrence the unit completes |
| An interruption that ends the instance records the Error it handled | `Final` | none: the unit removes the whole instance |
| A completion touches the idle scope occurrence its occurrence owns: its variables, its mark, the compensation records retained in it, the record of the loop whose instances ran in it | `Closing`, `Closed` | `vacated`: no other enabled unit places work in it, which the idle check and the subscriptions the completion ends give; `rooted`: a removal's unit works inside what it removes |
| An idle check reads what it ends: a called instance's variables for the Call's outputs, a loop's record | `Ending`, `Read.leaving` | `vacated` for the idle check too (`Vacates`): no other enabled unit places work in the scope occurrence it found idle |
| An instance of a loop is counted: its unit leaves the instance's scope occurrence, writes the loop's record and says that no item runs there any more | `Counting`, `Counted` | `claimed` for the body and `solo` for the instance's scope occurrence; that nothing stands in that scope occurrence any more (`Vacant`) |
| A firing ends the item its queue entry names; the account charges that use to the broadcast or the write that queued the entry, not to the fired unit | `resumes`, `Spends.resumes`, `Clash` | `resumed`: no other enabled unit uses what the entry resumes |
| The start of a called process evaluates items the unit that called it opened | `First` in `Wakened` | `solo` for the called instance's scope occurrence |
| A unit that ends all that hangs on an occurrence reads which scope occurrences it owns | `Unhosting.owners` | none beside `Unhosts` |
| An interrupted User Task's own item ends while the task's record and frame stand until its cancellation runs | `Ended`, `Wrote.gone`, `Read.gone` | none: the item is spent as a taken one is |

`completed` also asks the composition for two facts of the state it runs in (`Retaining`): a retained record is stored under its own completion (every writer keeps this: `retain`, the commit's renaming, the erasures), and nobody retained a record in the closed scope occurrence meanwhile, which `vacated` gives.

`raise` needed no new clause. In stage one it is a decision read off the scope occurrences around its thrower (`decide_seen`) and one action: it drops the held entries its catcher will clear and queues (`raise_eq`). It asks of admission that every catcher of an Error interrupts (`Critical`), and of the queue that a raise carries no decided catch and comes from no Scope (`Raisable`), which hold while no listener and no compensation raises; admitting either later has to extend this proof.

`arriveThrow` needed none either. A Signal throw reads the suspension and the name of the process instance around each item that waits for its address, so its effect places work at every such item's scope occurrence, which running beside a removal asks of it already (`Beside.seen`); Q2 owes that the element it names there is the one the subscription anchors at.

`behaveActivity` needed no clause. The hook reads the state its begin started from only for the role of its scope occurrence (`behaveActivity_arrived`). A decision writes its result at once only in a loop's instance; the account charges that to the visit that enters the element, so Q2 owes that no walk stops at such an instance.

A Call needed none either. The called instance's root is a scope occurrence the unit enters, so the root's record, bindings and instance data are its own; the starts opened there are subscriptions of the Call (`HangsOn.called`), and of what others may hold it writes only the index of what its occurrence owns. The proof asks that numbers are not exact (`Ctx.numbersExact`), which `orderInvariant` gives: a check on the exact number would read how many occurrences ran before.

A Call's return reads the variables of the called instance it ends. The account does not name them, since no other unit works there; the clause above says so. The proof uses that admission leaves a Call single copies only, none marked local (`copies_of_admit`), so the return never writes into the Call's own frame.

An interrupting Event Sub-Process also acts on the Sub-Process around it, whose boundaries it withdraws (`Interrupts.hostAt`); for that occurrence `claimed` follows from the removal the account charges, not from the queue naming each occurrence once.

Counting an instance is where two units of one loop meet: both go on with the body and write its record. `claimed` therefore excludes the pair, and the plan commutes the completions of one loop's instances as a group (Q5); Q2 and Q4 must not claim it. Beside any other unit the clause needs no premise on the pair that the older ones did not already need. Both hooks are one decision read off the loop's record and the completion condition's names (`completing`, `leaving`) and one action (`act`), and the action of entering the next instances is the one `behaveBody` takes.

An arrival at a join parks its own entry and reads nothing of the arrivals beside it, so two arrivals at one join are apart without a clause on the pair. The firing of a join is no unit of a pair: the joins of one round fire in a fixed order once nothing else is enabled.

An interrupting boundary and an interrupting start needed no clause of their own. They withdraw at once what a later cancellation or begin clears: the fired item, what waits for the host and hangs on it, and what waits or is held in the scope occurrences it owns (`Wipes`). Each operation is one `Step`, and steps compose and fold. The owner index names those scope occurrences and the fired item shows that its host stands, so neither the host's record nor their entries are read. The removal is charged to the visit the firing resumes (`breaking_sound`), as a raise's is.
