# What a listener's write reaches at an Activity's begin

Answer-free witnesses for [PC-TIMER-03](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list) and [PC-MESSAGE-01](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list), owned by R-69, R-18 and R-N4 of the [conformance risk register](../../../docs/kernel/CONFORMANCE-RISK-REGISTER.md#verdicts): a start or `create` listener of a Human Task writes a variable that a Timer duration, a timeout task listener's duration or a Message name expression of the same task reads, and each schedule asks whether the read sees the value the listener wrote or the value the instance started with. Each model declares the listener as a `camunda:executionListener` or `camunda:taskListener` whose `expression` writes through `execution` or `task`. All models are project-authored MIT source for the `cibseven-2.2.0` profile with no source overlay; every schedule is answer-free.

## Models

| Model | What it holds |
|---|---|
| [start-listener-timer](start-listener-timer.bpmn) | The Human Task `Host_Work` with a start execution listener that sets `limit` to `PT5S` and the interrupting Timer boundary `Limit` (duration `${limit}`) to the Human Task `Handler_Limit`; the normal flow leads to a None End. |
| [create-listener-timer](create-listener-timer.bpmn) | The same with a `create` task listener in place of the start listener. |
| [timeout-listener-timer](timeout-listener-timer.bpmn) | The Human Task `Host_Work` with a start execution listener that sets `limit` to `PT5S` and a `timeout` task listener `Timeout_Reminder` (duration `${limit}`) that sets `reminded` to `yes`; no boundary. |
| [start-listener-message-name](start-listener-message-name.bpmn) | The Human Task `Host_Work` with a start execution listener that sets `channel` to `late` and the interrupting Message boundary `Notice` on `Message_Notice` (name `${channel}`) to the Human Task `Handler_Notice`. |

## Schedules

| Schedule | Model | Question |
|---|---|---|
| [start-listener-timer-duration](start-listener-timer-duration.scenario.json) | start-listener-timer | The instance starts with `limit` `PT15S`; the Timer `Limit` is fired at 5,000 and at 15,000 and `Handler_Limit` is completed: which duration the Timer was armed with. |
| [create-listener-timer-duration](create-listener-timer-duration.scenario.json) | create-listener-timer | The same schedule over the `create` listener. |
| [timeout-listener-duration](timeout-listener-duration.scenario.json) | timeout-listener-timer | The instance starts with `limit` `PT15S`; the timeout Timer, addressed by `Host_Work`, is fired at 5,000 and at 15,000 and `Host_Work` is completed: which duration the timeout Timer was armed with, and whether the task keeps waiting after it fires. |
| [start-listener-message-name](start-listener-message-name.scenario.json) | start-listener-message-name | The instance starts with `channel` `early`; `Message_Notice` is delivered to `Notice` and `Handler_Notice` is completed: under which name the boundary was subscribed. |

The schedules carry no expected waits or variables; the retained CIB evidence is the answer. A firing the engine does not accept is a rejected command, which is itself an answer.
