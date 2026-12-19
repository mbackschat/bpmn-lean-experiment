# Intermediate Conditional catches and their race

Answer-free schedules for [PC-CONDITION-03](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list): an Intermediate Conditional catch whose predicate is already true or false when the token arrives, a change made before arrival, a change made after the wait was consumed, and a Conditional arm racing a Message arm and a Timer arm at an Event-Based Gateway. Conditional events re-evaluate on variable changes, which these schedules drive with `setVariables` commands. The [subscriptions semantics](../../../docs/kernel/semantics/SUBSCRIPTIONS-SEMANTICS-SPEC.md) own the meaning; the retained CIB Seven `2.2.0` answer is the target. The models are project-authored MIT source for the `cibseven-2.2.0` profile with no source overlay.

## Models

| Model | What it holds |
|---|---|
| [catches.bpmn](catches.bpmn) | A None Start, the Human Task `Prepare`, the Conditional catch `Catch_Ready` (`${ready == true}`, variable `ready`) and the Human Task `Proceed_Ready`. |
| [race.bpmn](race.bpmn) | A None Start, the Human Task `Prepare` and an Event-Based Gateway over the Conditional catch `Catch_Approved` (`${approved == true}`, variable `approved`) to `Approved`, the Message catch `Catch_Rejected` (`reject`) to `Rejected`, and the Timer catch `Catch_Expired` (`PT30S`) to `Expired`. |
| [arms.bpmn](arms.bpmn) | A None Start and an Event-Based Gateway over two Conditional catches, `Catch_Alpha` and `Catch_Beta`, both `${ready == true}` (variable `ready`), to the Human Tasks `Chosen_Alpha` and `Chosen_Beta`. The catches are declared alpha first; the gateway's Sequence Flows leave for beta first, so neither order can decide a ranking. |
| [own-input.bpmn](own-input.bpmn) | A None Start, the Conditional catch `Catch_Approved` (`${stage == 'approved'}`, variable `stage`) with the input parameter `stage` set to `approved`, and the Human Task `Release`. |

## Schedules

| Schedule | Model | Row | Case it exercises |
|---|---|---|---|
| [immediate-true](immediate-true.scenario.json) | catches | PC-CONDITION-03 | `ready` is `true` at the start; `Prepare` completes and `Proceed_Ready` completes. |
| [passive-false](passive-false.scenario.json) | catches | PC-CONDITION-03 | `ready` is `false` at the start; `Prepare` completes; `ready` is then set to `true` on the wait. |
| [absent-then-false-then-true](absent-then-false-then-true.scenario.json) | catches | PC-CONDITION-03 | `ready` is absent when `Prepare` completes; it is then created as `false` and set to `true` on the wait. |
| [change-before-arrival](change-before-arrival.scenario.json) | catches | PC-CONDITION-03 | `ready` is `false` at the start and is set to `true` while `Prepare` is open; `Prepare` then completes. |
| [changes-after-consumption](changes-after-consumption.scenario.json) | catches | PC-CONDITION-03 | The wait is satisfied; `ready` is then set to `false` and to `true` again on `Proceed_Ready`, which then completes. |
| [condition-wins](condition-wins.scenario.json) | race | PC-CONDITION-03 | `approved` is `false` at the start; `Prepare` completes; the Conditional arm is satisfied; the Message arm is then delivered and the Timer arm fired at 30,000; `Approved` completes. |
| [message-wins-then-condition-changes](message-wins-then-condition-changes.scenario.json) | race | PC-CONDITION-03 | `approved` is `false` at the start; `Prepare` completes; the Message arm is delivered; `approved` is then set to `true` on `Rejected`; `Rejected` completes. |
| [true-at-the-gateway](true-at-the-gateway.scenario.json) | race | PC-CONDITION-03 | `approved` is `true` at the start; `Prepare` completes and reaches the gateway; the Message arm is then delivered. |
| [timer-wins-then-condition-changes](timer-wins-then-condition-changes.scenario.json) | race | PC-CONDITION-03 | `approved` is `false` at the start; `Prepare` completes; the Timer arm fires at 30,000; `approved` is then set to `true` on `Expired`; `Expired` completes. |
| — | arms | PC-CONDITION-03 | Two true arms at the gateway with no ranking have no retained CIB answer: CIB fires the first true arm in `ScopeImpl.eventActivities` HashSet order, which follows identity hashes and so plausibly varies between JVM runs (a hypothesis, as CIB-LIM-0053 marks it); observed 2026-11-11, a hosted replay did not reproduce the retained answer of the dropped witness `gateway-two-true-arms` (`d69a66ae1`), so one retained answer is not a reproducible target ([#79](https://github.com/mbackschat/bpmn-lean-experiment/issues/79)). The input's ranking `conditionChoices` names the arm that wins ([CIB-LIM-0053](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-lim-0053--competing-conditional-items-true-at-one-evaluation-fire-in-the-inputs-ranked-order-which-cib-cannot-be-given)); the `arms-*` schedules below are its kernel-only witnesses. |
| [arms-true-at-arming-choose-alpha](arms-true-at-arming-choose-alpha.scenario.json) | arms | PC-CONDITION-03 | Kernel-only: `ready` is `true` at the start, ranked `Catch_Alpha`; the losing `Catch_Beta` is then addressed and `Chosen_Alpha` completes. |
| [arms-true-at-arming-choose-beta](arms-true-at-arming-choose-beta.scenario.json) | arms | PC-CONDITION-03 | Kernel-only: as `arms-true-at-arming-choose-alpha`, ranked `Catch_Beta`; `Catch_Alpha` is addressed and `Chosen_Beta` completes. Neither declaration order (alpha first) nor flow order (beta first) decides. |
| [arms-true-by-one-write-choose-beta](arms-true-by-one-write-choose-beta.scenario.json) | arms | PC-CONDITION-03 | Kernel-only: `ready` is `false` at the start and set to `true` on the wait, ranked `Catch_Beta`; `Catch_Alpha` is addressed and `Chosen_Beta` completes. |
| [arms-no-choice](arms-no-choice.scenario.json) | arms | PC-CONDITION-03 | Kernel-only: `ready` is `true` at the start with no ranking. |
| [arms-choice-not-candidate](arms-choice-not-candidate.scenario.json) | arms | PC-CONDITION-03 | Kernel-only: `ready` is `false` at the start; it is set to `true` on the wait ranked `Chosen_Alpha`, which opens no Conditional item, and then ranked `Catch_Alpha`; `Chosen_Alpha` completes. |
| [arms-choose-beta-then-write-again](arms-choose-beta-then-write-again.scenario.json) | arms | PC-CONDITION-03 | Kernel-only: ranked `Catch_Beta` at the start; `ready` is then set to `false` and to `true` again on `Chosen_Beta`, which then completes. |
| [kernel-submission-outside-domain](kernel-submission-outside-domain.scenario.json) | catches | PC-DATA-02 | Kernel-only: `Prepare` is completed with a value nested beyond the value domain, which is rejected `value-outside-domain`, then with `ready` true; `Proceed_Ready` completes. |
| [own-input-against-process-value](own-input-against-process-value.scenario.json) | own-input | PC-CONDITION-03 | `stage` is `draft` at the start; `Release` is then completed. Asks whether the catch's own input parameter, which names the variable its condition reads, makes the catch fire: the open question of [R-16](../../../docs/kernel/CONFORMANCE-RISK-REGISTER.md). |

## Notes for the target runners

- A write is addressed to the open wait or Human Task whose scope it is written in; a variable written while `Prepare` is open is written before the token reaches the catch or gateway.
- A gateway arm is addressed by its catch Event and the activation of the gateway occurrence that armed it.
- `own-input` has no wait before its catch, so the catch meets its condition in the start command. The kernel refuses an Event's input parameter (`event.inputOutput`, [CIB-LIM-0177](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-lim-0177--camundainputoutput-parameters-on-an-intermediate-or-end-event-are-refused)) until R-16 gives an Event its local scope, so the schedule carries no kernel answer.

The schedules carry no expected route, open wait, variable or Process state; the retained CIB evidence is the answer.

The `kernel-only` schedules name no CIB revision (`not-applicable`), so no CIB run takes them, and the differential compares the Lean kernel with the TypeScript kernel on them. A schedule that carries a ranking is kernel-only, since the CIB runner cannot be given one.
