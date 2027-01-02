# Operations reference

For the person who runs the product. The tables list every limit, answer code, engine code, setting, log line and time that such a person can meet, and what is removed when. Each row says what it means, what to do, and where to read more. A dash in "What to do" means that the row gives no action beyond what it says. What only the author of a model meets, and the product's inner pauses, are in [what this reference leaves out](OPERATIONS-LEFT-OUT-REGISTER.md).

## The parts of the product

| Name here | What it is |
|---|---|
| Temporal | The server that keeps the state of every instance and hands the engine its work. It has a database of its own. |
| engine Worker | The program that runs process instances. |
| server | The platform server: the web pages and the HTTP interface. |
| recovery Worker | Finishes what the server could not, and reads from the engine what the lists show. |
| migration | The command that prepares the platform's database. |
| platform database | PostgreSQL in shared mode; files in one directory in local mode. |
| entrance | The one Workflow of the engine that takes every Message, every Signal and every start by a timer or a Message, one after another, and knows every deployed version. In Temporal it is `runPopulationIngress`; codes, settings and logs call it the ingress or the population. |
| run | One stretch of an instance's history in Temporal; a long instance moves to a new one. |

## Finding your way

| You have | Look in |
|---|---|
| A code in an answer or on a page, such as `versionPending` | [Codes in an answer](#codes-in-an-answer) |
| A code that begins with `host.` | [Codes from the engine](#codes-from-the-engine) |
| Another code, such as `juel.dateRange`, or a model that behaves unexpectedly | [Limits](#limits) |
| A setting to write or correct | [Settings](#settings) |
| A line in a log | [Lines in the log](#lines-in-the-log) |
| Something that takes long or happens after a while | [Times](#times) |
| Something that is gone | [What is removed, and when](#what-is-removed-and-when) |

## Limits

Search for the code that the answer or the page shows; the groups say when you meet it. A deployment or a command that is refused changes nothing. Each entry links to the full description.

### A deployment is refused

| What you see | What it means | What to do | Entry |
|---|---|---|---|
| `timer.duration`, `timer.date`, `timer.cycle` or `timer.cron` at deployment; `timer-deadline` while it runs | Some Timer texts that CIB Seven accepts are refused, and a deadline beyond the number range cannot be kept. | In the model, write a duration as `PT5M`, a date with its time and zone as `2027-03-01T08:00:00Z`, a cycle as `R3/PT10M`, and a cron expression without names, `L`, `W` or `#`. A running instance: see [An instance that cannot go on](OPERATIONS-SPEC.md#an-instance-that-cannot-go-on). | [CIB-LIM-0003](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0003-timer-forms-cib-accepts-outside-the-profiles-subset-are-refused) |
| `deployment.messageStartName` | Under the CIB profiles two processes cannot both start on a Message of the same name, so the second is refused. | Give the Message another name in one of the two processes. Or first deploy a version of the other process that does not begin with it. | [CIB-LIM-0028](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0028--cib-keeps-a-root-message-start-name-unique-across-the-current-deployments-of-all-keys) |
| `work.rule.acrossDeployments` | A decision step in a called process that was copied from another deployment cannot find its decision table. | Put the caller and the called process into one BPMN file and deploy it with the DMN files. | [CIB-LIM-0036](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0036--a-business-rule-task-in-a-copy-of-another-deployments-process-is-refused) |
| `deployment.historyTimeToLive` | The history-time-to-live of the process is not a whole number of days. | Write whole days, such as `P365D`, before you deploy. | [CIB-LIM-0081](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0081--cib-refuses-deploying-a-process-whose-historytimetolive-its-parse-rejects) |
| `host.population.deploymentKeysBound`, `…deploymentMessageStartsBound` or `…messageStartSubscribersBound` | One file may hold 16 processes, one process may begin with 4 Messages, and 64 processes may begin with one Message name. | Divide the model. | [CIB-LIM-0141](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0141--a-population-refuses-a-deployment-of-more-than-16-process-keys-or-4-root-message-start-names-or-past-64-keys-subscribing-one-name) |
| `host.capacity.elementIdentifier` at deployment or start; `message-name-bound` or `signal-name-bound` while it runs | An identifier is longer than 255 bytes, or a Message or Signal name longer than 255 characters. | Shorten the identifier or the name in the model. A name that an expression forms from data: keep the data short. A running instance: see [An instance that cannot go on](OPERATIONS-SPEC.md#an-instance-that-cannot-go-on). | [CIB-LIM-0142](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0142--a-deployment-or-start-whose-element-flow-message-or-signal-identifier-passes-255-bytes-or-whose-message-or-signal-name-passes-255-characters-is-refused) |
| `expression.juel.depth`, `source.depth` or `codec.depth` | Something nests more than 200 levels: an expression, a file or a value. | Group a long chain of conditions or additions with parentheses, or replace it by a decision table. Send a value with fewer levels. | [CIB-LIM-0210](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0210--an-expression-a-source-or-a-submitted-value-that-nests-more-than-200-levels-is-refused) |
| `host.admission.noVerdict`; the page says the engine did not finish checking the model | The check of a model may take 10 seconds and 512 MB. Nothing is stored; the model is not judged. | Send it again. The same file gets the same answer for 10 minutes and is then checked anew. | [CIB-LIM-0215](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0215--a-document-whose-check-the-engine-does-not-finish-within-10-seconds-or-within-the-memory-one-check-may-take-is-not-deployed) |

### A start, a completion or a command with data is refused

| What you see | What it means | What to do | Entry |
|---|---|---|---|
| `value-outside-domain` or `codec.valueOutsideDomain` | A value is too large, too deeply nested, or a number or date of an unusual form. Nothing changed. | Keep a whole number beyond ±9,007,199,254,740,991 as a text. | [CIB-LIM-0014](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0014-the-portable-value-domain-rejects-at-ingress-a-value-cib-stores) |
| `multiInstance.counterTarget` or `multiInstance.resultShadowsInstance` | A result or mapping writes the name of a loop counter from inside the loop. | Give the field another name. To end a loop early, use its completion condition. | [CIB-LIM-0020](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0020-a-target-named-like-a-multi-instance-counter-inside-an-instance-is-refused) |
| `message-payload-not-accepted` | A Message carries data to a step that declares no place for it. | Send the Message without data, or have the model give that step a Data Output. | [CIB-LIM-0037](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0037--a-payload-offered-to-a-message-wait-without-a-data-output-commits-in-cib) |
| `variable-local-without-scope` or `local-variable-beside-path` | A local variable is written for a step that has no variables of its own. | Give the step an input parameter, so that it has variables of its own, or let the handler return an ordinary variable. A running instance: see [An instance that cannot go on](OPERATIONS-SPEC.md#an-instance-that-cannot-go-on). | [CIB-LIM-0099](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0099--cib-writes-a-local-variable-of-an-execution-that-is-not-a-scope-into-a-per-path-frame) |
| `delivery-variables-gateway-arm` or `delivery-variables-triggered-scope-…` | A Message carries variables that CIB Seven would lose silently; here it is refused. | Send ordinary Message variables. | [CIB-LIM-0197](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0197--cib-drops-a-correlations-local-or-triggered-scope-variables-with-the-execution-that-holds-them) |
| `variable-local` | A caller cannot set or remove one step's own variable. | Use `setVariables`, or give the step an input parameter of that name. | [CIB-LIM-0214](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0214--a-caller-cannot-set-or-remove-a-steps-own-variable) |

### A running instance does not move: an input is answered unsupported or rolled back, or a step is held

| What you see | What it means | What to do | Entry |
|---|---|---|---|
| `instance-end-reruns-outputs`, answered rolled back | Under the CIB profiles the last path of an instance ends at a step that has output parameters. Nothing moves. | In the model, draw an End Event behind the step. For the instance, see [An instance that cannot go on](OPERATIONS-SPEC.md#an-instance-that-cannot-go-on). | [CIB-LIM-0006](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0006-ending-an-instances-last-path-rolls-back-when-the-ending-flow-node-has-output-parameters) |
| `juel.resultOutsideDomain`, `juel.methodArgument` and other `juel.…` codes | An expression gives a result that the engine cannot hold or decide, which depends on the data. | For a negative zero, add 0 to the formula, as in `${qty / -4 + 0}`. | [CIB-LIM-0010](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0010-the-core-juel-level-answers-unsupported-where-cib-returns-a-value-outside-the-portable-domain-or-reaches-a-java-surface-the-kernel-does-not-decide) |
| `closure-bound` or `host.capacity.publicationBatch` | Too many automatic steps without a wait for one command. The instance does not move. | Other values may lead past it. | [CIB-LIM-0016](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0016-pinned-cib-runs-an-automatic-burst-beyond-the-kernels-closure-limit) |
| `script-host-object` or `script-value-unrepresentable` | A script uses `execution` or `Java`, or a value that a script cannot hold. | Check the model for it before the first instance runs. | [CIB-LIM-0052](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0052--the-profile-binds-no-host-object-and-types-a-script-result-by-its-value) |
| `multiInstance.collectionRemoved` | The list of a sequential loop is removed or emptied before a later item. | See [An instance that cannot go on](OPERATIONS-SPEC.md#an-instance-that-cannot-go-on). | [CIB-LIM-0054](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0054--a-sequential-multi-instance-collection-removed-or-null-before-a-later-instance-is-unsupported) |
| `flow.concurrentInterference` | One input starts work that a later interruption of the same input would remove before it first waits. | See [An instance that cannot go on](OPERATIONS-SPEC.md#an-instance-that-cannot-go-on). | [CIB-LIM-0055](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0055--work-an-earlier-firing-started-that-a-later-interruption-would-remove-before-its-first-wait-is-unsupported) |
| `mapping.valueOutsideDomain` | A value built by a parameter passes the size bounds. | See [An instance that cannot go on](OPERATIONS-SPEC.md#an-instance-that-cannot-go-on). | [CIB-LIM-0084](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0084--a-built-parameter-value-beyond-the-portable-bounds-is-unsupported) |
| `issuer-after-async-boundary` or `issuer-not-admitted` | Work behind an asynchronous mark needs to know which user acted. | See [An instance that cannot go on](OPERATIONS-SPEC.md#an-instance-that-cannot-go-on). | [CIB-LIM-0091](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0091--an-input-with-an-issuer-that-crossed-an-asynchronous-boundary-before-it-opens-an-effect-or-throws-a-signal-is-unsupported) |
| `task-date-text` | A due or follow-up date of a task has a form that is not supported. | Check the model for it before the first instance runs. | [CIB-LIM-0092](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0092--a-task-date-text-outside-the-subset-is-unsupported) |
| `task-priority-text`, `task-priority-type` or `task-priority-range` | A computed task priority cannot be decided. | See [An instance that cannot go on](OPERATIONS-SPEC.md#an-instance-that-cannot-go-on). | [CIB-LIM-0093](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0093--an-evaluated-task-priority-java-reads-and-the-kernel-does-not-decide-is-unsupported) |
| `task-candidate-empty` or `task-candidate-null` | A computed candidate user or group is empty or absent. | See [An instance that cannot go on](OPERATIONS-SPEC.md#an-instance-that-cannot-go-on). | [CIB-LIM-0094](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0094--an-evaluated-candidate-with-an-empty-or-absent-identity-is-unsupported) |
| `compensation-context-event-subprocess` or another `compensation-…` code | An Error that a compensation handler raises cannot be caught where the model catches it. | See [An instance that cannot go on](OPERATIONS-SPEC.md#an-instance-that-cannot-go-on). | [CIB-LIM-0095](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0095--cib-fails-or-strands-a-compensation-handlers-raise-caught-by-its-completed-subjects-own-catchers) |
| `async-boundary-failure` or `signal-after-async-boundary` | An asynchronous mark beside parallel branches that the engine does not claim to support. | See [An instance that cannot go on](OPERATIONS-SPEC.md#an-instance-that-cannot-go-on). | [CIB-LIM-0139](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0139--the-job-of-a-mark-the-kernel-crosses-runs-inside-the-command-that-left-it) |
| `decision-result-outside-domain` | A decision gives a result past the size bounds. | See [An instance that cannot go on](OPERATIONS-SPEC.md#an-instance-that-cannot-go-on). | [CIB-LIM-0140](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0140--a-decision-result-outside-the-value-domain-is-refused-or-unsupported) |
| `issuer-not-admitted` | A service result leads into a called process that names who started it. | See [An instance that cannot go on](OPERATIONS-SPEC.md#an-instance-that-cannot-go-on). | [CIB-LIM-0187](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0187--a-call-an-effect-result-reaches-whose-process-names-an-initiator-is-unsupported) |
| A held step; the page says the script uses `execution` or Java | A script writes into another step's variables. | See [An instance that cannot go on](OPERATIONS-SPEC.md#an-instance-that-cannot-go-on). | [CIB-LIM-0195](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0195--a-scripts-write-into-another-execution-is-refused) |
| `value-opaque` | Something reads the content of a file, bytes, JSON or XML value, which is never read. | See [An instance that cannot go on](OPERATIONS-SPEC.md#an-instance-that-cannot-go-on). | [CIB-LIM-0196](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0196-an-opaque-values-content-is-never-read) |
| `value.outsideDomain` or `write.valueOutsideDomain` | A gathered list or a value that the model states passes the size bounds. | See [An instance that cannot go on](OPERATIONS-SPEC.md#an-instance-that-cannot-go-on). | [CIB-LIM-0198](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0198--a-value-a-run-gathers-or-a-model-states-outside-the-value-domain-is-refused-or-unsupported) |
| `call-start-conditional-writes` | A called process whose conditional start would fire again for its inputs. | See [An instance that cannot go on](OPERATIONS-SPEC.md#an-instance-that-cannot-go-on). | [CIB-LIM-0200](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0200--a-called-start-whose-root-conditional-start-cib-fires-again-for-an-input-is-unsupported-under-eachwrite) |
| `multiInstance.countCapacity` | A loop has more than 20,000 items. | Check the model for it before the first instance runs. | [CIB-LIM-0208](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0208--a-multi-instance-loop-of-more-than-20000-instances-is-unsupported) |
| `juel.textCapacity`, `juel.decimalRange` or `expression.juel.visits` | An expression builds a very long text or number, or has too many parts. | Shorten the text before it is lengthened, or compute it in a service step. | [CIB-LIM-0209](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0209--an-expression-that-computes-a-text-of-more-than-32768-utf-16-units-reads-a-number-or-computes-a-decimal-of-more-than-4096-digits-is-unsupported-and-one-of-more-than-1000-nodes-is-refused) |
| `juel.dateText`, `juel.dateCount`, `juel.dateRange` or `timer-date` | A formula prints a date, counts by a non-whole number, or leaves the years 1 to 9999. | See [An instance that cannot go on](OPERATIONS-SPEC.md#an-instance-that-cannot-go-on). | [CIB-LIM-0211](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0211--a-formula-that-turns-a-date-into-text-counts-a-step-by-anything-but-an-int-or-leaves-the-years-1-to-9999-is-unsupported) |

### Messages and Signals do not arrive where you expect

| What you see | What it means | What to do | Entry |
|---|---|---|---|
| Some receivers of one Message or Signal are done and others not, after a failure | Each receiving instance is committed on its own. This is intended. | Nothing: intended behaviour. | [CIB-LIM-0029](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0029--withdrawn-cib-commits-every-receiver-of-one-stimulus-together-the-kernel-each-receiver-on-its-own) |
| The sender goes on before the receivers of its Signal have taken it | This order is intended. | Nothing: intended behaviour. | [CIB-LIM-0030](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0030--withdrawn-the-kernel-finishes-a-throwers-step-before-other-instances-receive-its-signal) |
| A Message for an item of a loop is not matched | A local correlation criterion does not find the loop's element variable. | Send the criterion in `match` and not in `matchLocal`. Where several items wait at once it then fits them all, so have the model give each item a Message name of its own, such as `payment-${item}` at a catching event. | [CIB-LIM-0039](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0039--cib-reads-a-local-criterion-at-a-message-receive-task-in-a-scope-of-its-own) |
| A modelled correlation key is not read from the Message | The value of the key comes from whoever sends the Message. | Send the key's value with the Message. | [CIB-LIM-0071](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0071--the-kernel-takes-a-modeled-keys-value-from-the-delivery-never-from-a-correlation-propertys-retrieval-expression) |
| `host.population.registrationCapacity` or `…addressKeyCapacity`; instances stop | At most 8,192 instances can wait for Messages or Signals, with 65,536 addresses in all. | Watch the page Incidents: it warns from 80 percent and lists the stopped instances. | [CIB-LIM-0143](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0143--a-population-holds-at-most-8192-waiting-chains-or-65536-registered-address-keys-whichever-is-reached-first) |
| `host.population.fanOutCapacity`, or a Signal misses waiting instances | One Message, Signal, condition or timer reaches at most 1,000 instances. | Look at the Incidents page: it tells which Signals left somebody out. First repair or end those that failed, since they come first again. Then a new Signal reaches the others, but also whoever waits again, and begins its processes once more. | [CIB-LIM-0144](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0144--one-population-command-reaches-at-most-1000-receivers-its-cascades-included-and-a-scan-past-them-is-refused-for-the-cap-first) |
| `host.population.historyBudget` | The search for receivers is more than the engine can record at once. | Narrow the search. | [CIB-LIM-0158](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0158--a-population-scan-whose-pages-would-pass-the-ingresss-event-history-budget-is-refused-or-stops-a-cascade-after-the-ingress-rolls-over-where-that-gives-more-room) |
| `ambiguous`, `noMatch` or an unexpected new start while instances change | The instances are asked one after another, not at one moment. | Give each instance its own correlation value. | [CIB-LIM-0205](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0205--the-temporal-host-reads-a-populations-receivers-at-different-instants) |
| A Message answered `failed` with `workflow-closed` or `unknown-message-subscription` | The receiver took another input meanwhile. Nothing changed. | Send it again with a new `commandId`. | [CIB-LIM-0206](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0206--on-the-temporal-host-a-message-publication-may-fail-at-a-receiver-that-took-another-input-meanwhile) |
| A Signal misses an instance, or reaches one that began to wait after it was thrown | A thrown Signal is delivered a moment after the step that threw it. | Change the model so that the wait is open before the Signal is sent, on a parallel branch beside the task before the sending step. | [CIB-LIM-0212](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0212--on-the-temporal-host-a-thrown-signal-reaches-the-instances-that-wait-when-it-is-performed-not-when-it-is-thrown) |
| A Message matched on a variable of a finished part of the process is not matched | Only variables of parts that still run are read. | Write the value to a variable of the process. | [CIB-LIM-0217](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0217--cibs-correlation-also-reads-variables-of-finished-scopes-and-a-user-tasks-own) |
| A Message for a boundary of a sequential loop is not matched | The boundary cannot read the open item's data. | Send the criterion in `match` and not in `matchLocal`: the variable of the open item is then found. | [CIB-LIM-0218](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0218--cib-lets-a-boundary-on-a-sequential-loop-read-the-open-instances-element-by-a-local-criterion) |
| An instance that a Signal started has no initiator | A Signal thrown after a service result carries no user. | In the model, hand the name over with the Signal: a `camunda:in` whose target is the variable that the started process names as its initiator. | [CIB-LIM-0220](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0220--a-signal-thrown-behind-an-effects-result-carries-no-user) |

### An operator action of CIB Seven is missing, or an incident shows less

| What you see | What it means | What to do | Entry |
|---|---|---|---|
| No operation to read or set a task's own variables | The platform offers none. | No action. | [CIB-LIM-0130](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0130--the-kernel-offers-no-non-local-task-variable-form-and-product-2-no-task-variable-operation) |
| An incident shows only the last failure | No message, creation time, failed step or cause is kept for a failed job. | No action. | [CIB-LIM-0131](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0131--a-failed-jobs-incident-publishes-no-message-creation-time-failed-activity-or-cause) |
| A calling instance shows no incident of its called process | A failure is shown once, on the instance where it happened. | Look at the called instance. | [CIB-LIM-0132](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0132--cib-raises-a-failed-jobs-incident-again-on-each-calling-instances-call-activity) |
| `job-retries-exhausted` | A job without retries left cannot be run by hand. | Retry it; then it runs again. | [CIB-LIM-0133](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0133--executing-a-job-without-retries-is-refused-job-retries-exhausted) |
| `unknown command action kind` for retries of a job definition | Retries cannot be set for all jobs of a definition. | No action. | [CIB-LIM-0134](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0134--setting-retries-by-job-definition-is-refused) |
| `job-delete` | A job cannot be deleted. | No action. | [CIB-LIM-0135](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0135--deleting-a-job-is-refused) |
| No way to annotate an incident | The platform keeps no operator's note on an incident. | No action. | [CIB-LIM-0136](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0136--annotating-an-incident-is-refused) |
| `incident-create` or `incident-resolve` | An incident cannot be created or resolved by hand. | No action. | [CIB-LIM-0137](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0137--creating-a-failedjob-incident-by-hand-is-refused) |
| `incident-retry-count` or `incident-retry-due` | A retry gives exactly one more try, with no other count and no due time. | No action. | [CIB-LIM-0138](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0138--an-operators-retries-other-than-one-or-a-due-time-on-a-failed-job-are-refused) |
| Operations, Timers shows a date without an instance | A start by a timer that fails is rolled back: no retry and no incident. | Look at Operations, Timers. | [CIB-LIM-0146](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0146--a-timer-start-whose-job-fails-rolls-its-start-back-where-cib-lowers-the-jobs-retries-to-an-incident) |
| A failure message of an incident is cut off | 666 characters of it are kept. | No action. | [CIB-LIM-0171](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0171--an-incident-cause-is-cut-to-whole-characters-within-cibs-666-utf-16-units-the-cause-and-a-message-waits-resolved-name-are-published-but-not-claimed) |

### It behaves differently from CIB Seven, without any error

| What you see | What it means | What to do | Entry |
|---|---|---|---|
| A new decision table does not change running or older instances | The table is fixed when the process is deployed. | Deploy the process again with the new table. | [CIB-LIM-0015](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0015-a-latest-decision-reference-binds-at-program-assembly) |
| A caller goes on using the old version of a called process | The called version is fixed when the caller is deployed. | Deploy the caller again. | [CIB-LIM-0031](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0031--withdrawn-a-call-binds-its-callee-when-its-caller-is-deployed-cib-at-each-invocation) |
| Another path wins than under CIB Seven when two conditions become true together | The product's own order decides. | Write the conditions so that only one of them can become true at a time. | [CIB-LIM-0053](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0053--competing-conditional-items-true-at-one-evaluation-fire-in-the-inputs-ranked-order-which-cib-cannot-be-given) |
| Values of output parameters are missing after an interruption | A step that an interruption removes writes no outputs. | Check later steps that read such a variable. | [CIB-LIM-0057](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0057--cib-runs-the-output-parameters-of-an-activity-an-interruption-removes) |
| Workers of CIB Seven cannot connect | There is no fetch-and-lock interface; service steps are done by the engine's own handlers. | Write a handler: [Service handlers: Writing a handler](../packages/effect-handlers/README.md#writing-a-handler). | [CIB-LIM-0090](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0090--an-external-task-is-performed-through-the-effect-contract-never-through-cibs-fetch-and-lock-protocol) |
| A variable set inside a Sub-Process is missing outside it, or the other way round | A data object of a Sub-Process is a variable of its own. | Check for such name clashes. Change the `id` of the data item, or remove it if both sides are meant to share the value. | [CIB-LIM-0213](CIB-BPMN-RELATION-REGISTER.md#cib-lim-0213--cib-ignores-a-sub-processs-property-or-data-object-so-a-variable-of-its-name-is-one-variable-in-cib-and-two-in-the-kernel) |

## Codes in an answer

An answer that fails carries `{"error": {"code": …, "message": …}}`. The message is the one the page shows. Search for the code; the groups follow what went wrong.

### The request itself is wrong

| Code | HTTP | What it means | What to do | Safe to repeat | Read more |
|---|---|---|---|---|---|
| `invalidRequest` | 400, or 422 | The request is malformed or a value in it is not allowed. | Correct the request. | Yes: nothing was done. | [Incidents: HTTP contract](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#http-contract) |
| `methodNotAllowed` | 405 | The address does not take this HTTP method. | Use the method that the answer names. | Yes: nothing was done. | [Incidents: HTTP contract](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#http-contract) |
| `unsupportedMediaType` | 415 | The body has the wrong content type. | Send JSON, or a multipart form for a deployment. | Yes: nothing was done. | [Incidents: HTTP contract](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#http-contract) |
| `payloadTooLarge` | 413 | The body or a file is over its size limit. | Send less. | Yes: nothing was done. | [Incidents: HTTP contract](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#http-contract) |
| `formValidationFailed` | 422 | The values of a task's form are not valid. The answer lists the fields. | Correct the values and complete again. | Yes: nothing was sent to the engine. | [Human work: HTTP resources](BPM-PLATFORM-HUMAN-WORK-SPEC.md#http-resources) |
| `formValueIncompatible` | 422 | What was submitted no longer fits what the task asks for. | Open the task again. | Yes: nothing was done. | [Human work: Tasks without a form](BPM-PLATFORM-HUMAN-WORK-SPEC.md#tasks-without-a-form) |

### Who you are

| Code | HTTP | What it means | What to do | Safe to repeat | Read more |
|---|---|---|---|---|---|
| `notSignedIn` | 401 | Nobody is signed in, or the request did not come through your sign-in gateway. | Sign in. If it stays, check the gateway settings and the secret. | Yes: nothing was read or done. | [Sign-in guide: When people cannot work](SIGN-IN-GUIDE.md#when-people-cannot-work) |
| `forbidden` | 403 | This person may not do this, or a change came from another web address. | Sign in as somebody of the needed group, or correct the web server in front. | Yes: nothing was done. | [Human work: Current actor and authorization](BPM-PLATFORM-HUMAN-WORK-SPEC.md#current-actor-and-authorization) |
| `personChanged` | 409 | Another person is signed in than the page was opened for. | Reload the page. | Yes: nothing was done. | [Human work: Current actor and authorization](BPM-PLATFORM-HUMAN-WORK-SPEC.md#current-actor-and-authorization) |
| `personNotNamed` | 403 | The gateway does not name the person or the groups readably, or names them twice. | Sign in again; else correct the web server in front. | Yes: nothing was done. | [Sign-in guide: When people cannot work](SIGN-IN-GUIDE.md#when-people-cannot-work) |

### The state of things says no

| Code | HTTP | What it means | What to do | Safe to repeat | Read more |
|---|---|---|---|---|---|
| `notFound` | 404 | There is no such thing, or this person may not see it. | Check the address. | Yes: nothing was changed. | [Incidents: How a page keeps up](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#how-a-page-keeps-up) |
| `conflict` | 409 | The identifier already belongs to something else, the state changed meanwhile, or the engine refused a version. | Read the message and reload. For another instance use a new identifier. | The same request gets the same refusal. | [Human work: Selected account](BPM-PLATFORM-HUMAN-WORK-SPEC.md#selected-account) |
| `versionNotRestorable` | 409 | The engine has no such version with exactly these files. Nothing was stored. | Choose the original files, or deploy them as a new version. | Yes: same answer. | [Incidents: Versions lost with the database](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#versions-lost-with-the-database) |
| `engineDeploymentsFull` | 409 | The engine has taken all the deployments it can ever take. This version is refused for good. | New versions need another installation with its own engine. | Repeating does not help. | [Incidents: How many deployments an engine takes](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#how-many-deployments-an-engine-takes) |
| `versionPending` | 409 | The version is stored but not yet in use; the platform tries again by itself. | Do not send the file again. Read the message. | Sending again is not needed. | [Server: Running the server](../platform/apps/server/README.md#running-the-server) |
| `completionUnderway` | 409 | An earlier completion of this task is on its way. This one was not stored or sent; your claim stays. | Wait, then send the earlier action ID again to learn how it ended. | Yes: nothing was done. | [Human work: Completion lifecycle](BPM-PLATFORM-HUMAN-WORK-SPEC.md#completion-lifecycle) |
| `cancelUnderway` | 409 | A cancellation of this instance has no final result yet, so a Retry or Release is declined. | Wait for the cancellation to end. | Yes: nothing was stored, sent or recorded. | [Incidents: A cancellation comes first](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#a-cancellation-comes-first) |
| `scheduleIdTaken` | 409 | The ID of the planned start is already taken in the engine. | Use another ID. | Same answer: nothing was done. | [Scheduling: Taken Schedule ID](BPM-PLATFORM-DEFINITION-SCHEDULING-SPEC.md#taken-schedule-id) |
| `scheduleNotInForce` | 409 | The planned start that is stored here is not in force in the engine. | Read the message and the server's log. | Nothing was done. | [Scheduling: Not as stored](BPM-PLATFORM-DEFINITION-SCHEDULING-SPEC.md#not-as-stored) |
| `noDiagram` | 404 | The file has no usable drawing and the platform cannot draw one. The version runs as before. | Draw it in a BPMN editor and deploy a new version. | Yes: it only reads. | [Migration: Versions without a diagram](../platform/apps/postgresql-migrate/README.md#versions-without-a-diagram) |
| `deletionNotAvailable` | 409 | This installation cannot delete ended instances. Nothing was changed. | Nothing. | Yes: same answer. | [Incidents: Deletion of ended instances](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#deletion-of-ended-instances) |
| `instanceDeleted` | 410 | The instance had ended and its data was deleted, which this release never does. Its ID stays used for 400 days at least, and for good if a planned start named it. | For another instance use a new `startId`. | Same answer until then. After that 404, and the same `startId` begins a second instance. | [Incidents: Deletion of ended instances](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#deletion-of-ended-instances) |

### It cannot be told or done just now

| Code | HTTP | What it means | What to do | Safe to repeat | Read more |
|---|---|---|---|---|---|
| `workSnapshotUnavailable` | 503 | The tasks, or this task, cannot be read now. | Try again; the message says when to look further. | Yes. | [Human work: Tasks without a form](BPM-PLATFORM-HUMAN-WORK-SPEC.md#tasks-without-a-form) |
| `incidentSnapshotUnavailable` | 503 | The incident or held step cannot be read now. | Try again in a few minutes. | Yes. | [Incidents: HTTP contract](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#http-contract) |
| `executionPublicationUnavailable` | 503 | The history or diagram state of the instance cannot be shown. | Try again. In local mode a history that is too long is never shown. | Yes: it only reads. | [Server: Running the server](../platform/apps/server/README.md#running-the-server) |
| `flowNodeMetricsUnavailable` | 503 | The figures of a version cannot be counted now. | Try again. | Yes: it only reads. | [Server: Running the server](../platform/apps/server/README.md#running-the-server) |
| `operatorAuditUnavailable` | 503 | The whole operator history of the instance cannot be exported now. | Try again; look at the server's log. | Yes: it only reads. | [History export: Failure and integrity behavior](BPM-PLATFORM-OPERATOR-HISTORY-AUDIT-EXPORT-SPEC.md#failure-and-integrity-behavior) |
| `correlationUnavailable` | 503 | This installation or this version takes no correlated Messages, or they cannot be told now. Nothing was sent. | Read the message. Waiting may not help. | Yes: nothing was sent. | [Messages: A wait needs its key](BPM-PLATFORM-MESSAGE-INGRESS-SPEC.md#a-wait-needs-its-key) |
| `startFailing` | 503 | The engine has this start and failed to carry it on at least five times in a row. It keeps trying. | Wait: the engine keeps trying. | The same request, yes. A new `startId` makes a second instance. | [Human work: Selected account](BPM-PLATFORM-HUMAN-WORK-SPEC.md#selected-account) |
| `engineVersionsUnavailable` | 503 | The engine did not say which versions it has. Nothing was stored. | Check that the engine runs with a Worker, then deploy again. | Yes. | [Server: Running the server](../platform/apps/server/README.md#running-the-server) |
| `engineUnanswered` | 503 | The engine did not answer in time. A Message may still be delivered; a release of instances released nothing. | Send exactly the same request again later. | Yes, with the same `commandId` or release ID. | [Messages: A wait needs its key](BPM-PLATFORM-MESSAGE-INGRESS-SPEC.md#a-wait-needs-its-key) |
| `startUndecided` | 503 | It cannot be confirmed yet whether the instance was started; it may exist. | Wait, then send exactly the same request. Do not use a new `startId`. | The same request, yes. A new `startId` can make a second instance. | [Server: A start whose outcome stays unknown](../platform/apps/server/README.md#a-start-whose-outcome-stays-unknown) |
| `operatorNeeded` | 503 | Nothing goes on until whoever runs the platform acts. | Read the message and the logs. A stored start is sent later by itself. | The same request, yes. A new `startId` can make a second instance. | [Human work: Selected account](BPM-PLATFORM-HUMAN-WORK-SPEC.md#selected-account) |

### The server failed

| Code | HTTP | What it means | What to do | Safe to repeat | Read more |
|---|---|---|---|---|---|
| `internalFailure` | 500 | The server failed: damaged data, a database failure, or no answer in time. It may still take effect. | Read the server's log line, then send the same request again. | The same request under the same identifier, yes. A new identifier can do it twice. | [Server: Running the server](../platform/apps/server/README.md#running-the-server) |

## Codes from the engine

These codes begin with `host.`. They stand on a page, in an answer or in the server's log. Search for the code; the groups follow what you were doing.

### A version is refused because this installation does not serve it

| Code | Where you see it | What it means | What to do | Read more |
|---|---|---|---|---|
| `host.timers` | Definitions page: version refused | The model needs Timers, which this installation does not serve. | The setting `servedRequirements` in `PLATFORM_ENGINE_DEPLOYMENT_JSON` says what this installation serves. | [Server: Running the server](../platform/apps/server/README.md#running-the-server) |
| `host.messages` | Definitions page: version refused | The model needs Messages, which this installation does not serve. | The setting `servedRequirements` in `PLATFORM_ENGINE_DEPLOYMENT_JSON` says what this installation serves. | [Server: Running the server](../platform/apps/server/README.md#running-the-server) |
| `host.effects` | Definitions page: version refused | The model needs service steps or Scripts, which this installation does not serve. | The setting `servedRequirements` in `PLATFORM_ENGINE_DEPLOYMENT_JSON` says what this installation serves. | [Server: Running the server](../platform/apps/server/README.md#running-the-server) |
| `host.userTasks` | Definitions page: version refused | The model needs user tasks, which this installation does not serve. | The setting `servedRequirements` in `PLATFORM_ENGINE_DEPLOYMENT_JSON` says what this installation serves. | [Server: Running the server](../platform/apps/server/README.md#running-the-server) |
| `host.calls` | Definitions page: version refused | The model needs Call Activities, which this installation does not serve. | The setting `servedRequirements` in `PLATFORM_ENGINE_DEPLOYMENT_JSON` says what this installation serves. | [Server: Running the server](../platform/apps/server/README.md#running-the-server) |
| `host.requestLoop` | Definitions page: version refused | The model can ask the engine something inside a transaction. No installation serves that. | No setting changes this. | [Human work: Selected account](BPM-PLATFORM-HUMAN-WORK-SPEC.md#selected-account) |

### A deployment or a changed program is refused

| Code | Where you see it | What it means | What to do | Read more |
|---|---|---|---|---|
| `host.call.binding` | Definitions page: version refused | A Call Activity binds by version, version tag or deployment, which cannot be carried over. | Set the binding to `latest`, or put both processes into one file. | [Guide for CIB Seven users: Call Activities and decisions](CIB-SEVEN-MIGRATION-GUIDE.md#call-activities-and-decisions) |
| `host.call.options` | Definitions page: version refused | A Call Activity cannot be bound because of its options. | Deploy the called process again with the profile of the caller, then the caller. | [Guide for CIB Seven users: Call Activities and decisions](CIB-SEVEN-MIGRATION-GUIDE.md#call-activities-and-decisions) |
| `host.call.namespace` | Definitions page: version refused | Under the profile `bpmn-2.0.2` the file of the called process has another `targetNamespace`. | Declare that namespace in the calling file and name the process with it, or give both files one `targetNamespace`. | [Guide for CIB Seven users: Call Activities and decisions](CIB-SEVEN-MIGRATION-GUIDE.md#call-activities-and-decisions) |
| `host.call.messageId` | Definitions page: version refused | A Call Activity cannot be bound because of a Message identifier. | Do what the refusal says: give one of the two Messages an id of its own, or deploy the processes it names again. | [Guide for CIB Seven users: Call Activities and decisions](CIB-SEVEN-MIGRATION-GUIDE.md#call-activities-and-decisions) |
| `host.call.deploymentLost` | Definitions page: version refused | The engine lost the deployed version that the call should use. | Deploy the called process again, then the caller. | [Lifecycle: Lost deployments](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#lost-deployments) |
| `host.deployment.programChanged` | Version page and answer to a start | After an update the files of a version compile differently. It cannot be started by hand any more; running instances go on. | Deploy the file again and start the new version. | [Engine API: What you can do](../packages/engine-api/README.md#what-you-can-do) |
| `host.admission.noVerdict` | Definitions page: the engine did not finish checking the model | The check did not finish. The model is not judged. | Send the same request again. | [Lifecycle: Verdict before the Workflow](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#verdict-before-the-workflow) |

### Too much data, or too much at once

| Code | Where you see it | What it means | What to do | Read more |
|---|---|---|---|---|
| `host.capacity.program` | A deployment or start is refused | The compiled model is over 192 KiB. | Make the model or its decision tables smaller; the refusal says what the tables take. | [Lifecycle: Workflow-chain capacity](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#workflow-chain-capacity) |
| `host.capacity.elementIdentifier` | A deployment or start is refused | An identifier of an element, flow, Message or Signal is over 255 bytes. | Shorten the identifier or name that the refusal gives, and deploy the file again. | [Lifecycle: Workflow-chain capacity](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#workflow-chain-capacity) |
| `host.capacity.commandIdentifier` | A request is refused before it is sent | A command identifier is over 1,024 bytes. | Send it under a shorter command identifier. | [Lifecycle: Workflow-chain capacity](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#workflow-chain-capacity) |
| `host.capacity.start` | The answer to a start | The start values are over 64 KiB. | Start it with fewer or shorter values. | [Lifecycle: Workflow-chain capacity](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#workflow-chain-capacity) |
| `host.capacity.stimulus` | The answer says a value is longer than the engine stores | The data of a completion, Message or other input is over 64 KiB. | Send a shorter value. | [Lifecycle: Workflow-chain capacity](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#workflow-chain-capacity) |
| `host.capacity.state` | The answer to a command; Incidents page for a held or failing step | The instance would hold more than 256 KiB. | Shorter texts can help. | [Lifecycle: Workflow-chain capacity](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#workflow-chain-capacity) |
| `host.capacity.publicationBatch` | The answer to a command: too many steps at once; Incidents page | One step would record more history than fits. | Other values may lead past it. | [Lifecycle: Workflow-chain capacity](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#workflow-chain-capacity) |
| `host.capacity.effectRequest` | The answer to a command; Incidents page | The data handed to a service is over 64 KiB. | Shorter texts can help. | [Lifecycle: Workflow-chain capacity](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#workflow-chain-capacity) |
| `host.capacity.scriptRequest` | The answer to a command, or a held step | The data handed to a Script is over 64 KiB. | Shorten the texts, or let the script name fewer variables. | [Lifecycle: Workflow-chain capacity](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#workflow-chain-capacity) |
| `host.capacity.handlerKey` | The answer to a command or a deployment | The protocol and operation names of a service are together over 720 bytes, or empty. | Shorten the service's protocol or operation name in the model, or fill in the empty one. | [Lifecycle: Workflow-chain capacity](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#workflow-chain-capacity) |
| `host.capacity.pendingTimers` | The answer to a command | The instance would wait for more than 64 Timers at once. | Other values may lead past it. | [Lifecycle: Workflow-chain capacity](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#workflow-chain-capacity) |
| `host.capacity.effectResult` | Incidents page: the step is held | A service's answer is over 64 KiB. The instance goes on elsewhere. | Look at the Incidents page: the step is held there. | [Lifecycle: Workflow-chain capacity](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#workflow-chain-capacity) |
| `host.capacity.handOff` | The answer to a command: too much data | A thrown Signal is too large to hand to its receivers. | Shorter texts can help. | [Lifecycle: Workflow-chain capacity](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#workflow-chain-capacity) |
| `host.capacity.continuation` | The answer to a command; or no request is taken any more | What an instance, or the entrance, carries to its next Temporal run is over 448 KiB. | Shorter texts can help an instance; where the engine takes no request any more, give the line to whoever maintains the engine. | [Lifecycle: Workflow-chain capacity](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#workflow-chain-capacity) |
| `host.capacity.history` | The page says the instance is busy or the outcome is open; nothing is recorded | The current Temporal run of the instance is full; it takes no new input until it moves on, except one that ends or frees it. | Try again later. | [Lifecycle: Workflow-chain capacity](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#workflow-chain-capacity) |
| `host.capacity.updates` | The page says the instance is busy or the outcome is open; nothing is recorded | The current run has taken 1,500 inputs (1,900 for Messages and Signals). | Try again later. | [Lifecycle: Workflow-chain capacity](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#workflow-chain-capacity) |
| `host.capacity.updatesInFlight` | The page says the instance is busy or the outcome is open; nothing is recorded | Eight requests to one instance are already under way. | Try again later. | [Lifecycle: Workflow-chain capacity](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#workflow-chain-capacity) |

### The request was not taken: send it again

| Code | Where you see it | What it means | What to do | Read more |
|---|---|---|---|---|
| `host.chain.movedOn` | The page says the instance is busy or the outcome is open; nothing is recorded | The instance moved to a new Temporal run each time the request was sent. Nothing was judged. | Send the same request again. | [Lifecycle: Result contract](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#result-contract) |
| `host.worker.inputSkipped` | The page says the instance is busy or the outcome is open; nothing is recorded | A Worker passed over the request each time. Nothing was judged. | Send the same request again. | [Lifecycle: Repeated inputs](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#repeated-inputs) |
| `host.population.queueFull` | A request is not taken; the platform sends it again | The entrance has no room for one more command right now. | Nothing: it passes. | [Lifecycle: Workflow-chain capacity](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#workflow-chain-capacity) |
| `host.population.handOffsWaiting` | A request is not taken | The entrance is still handing on starts and Signals. | Nothing: it passes. | [Lifecycle: Workflow-chain capacity](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#workflow-chain-capacity) |
| `host.population.nextRun` | A request or deployment is not taken | The entrance is moving to its next run, or two model checks are under way. | Nothing: it is asked again. | [Lifecycle: Verdict before the Workflow](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#verdict-before-the-workflow) |
| `host.population.calledOvertaken` | A deployment, which the platform puts together again | Another deployment changed the called processes meanwhile. | Nothing: it is repeated. | [Lifecycle: Population command records](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#population-command-records) |

### The engine as a whole stands or is gone

| Code | Where you see it | What it means | What to do | Read more |
|---|---|---|---|---|
| `host.population.absent` | Answers say the engine has no population; server log | The entrance was never made, its making broke off, or Temporal removed it. | Check the address first. If no version is registered yet, run the engine Worker's command `create-population`. If one is, make no new engine, and put back Temporal and the platform database together, the platform's from the older backup ([how](OPERATIONS-SPEC.md#you-back-up-or-restore)). | [Incidents: The engine of this environment](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#the-engine-of-this-environment) |
| `host.population.ended` | Answers say the engine has no population; server log | The entrance was ended by an operator or a fault. Nothing begins it again. | Check the address first. If it is right, put back Temporal and the platform database together, the platform's from the older backup ([how](OPERATIONS-SPEC.md#you-back-up-or-restore)). Only before the first registered version is a new engine, on another Task Queue, enough. | [Incidents: The engine of this environment](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#the-engine-of-this-environment) |
| `host.population.actionFailed` | Answers say the engine stands still; Incidents page | One of the engine's own actions failed for good and is repeated each minute. | Remove the cause. Temporal shows it at the pending Activity of the entrance's Workflow; do not complete that Activity by hand. | [Lifecycle: What the ingress says of itself](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#what-the-ingress-says-of-itself) |
| `host.population.shardLost` | Answers say the engine stands still; Incidents page | A part of the entrance's data is gone from Temporal or closed. | Reset the ended Workflow while Temporal still keeps it. | [Lifecycle: What the ingress says of itself](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#what-the-ingress-says-of-itself) |
| `host.population.receiverUnanswered` | A Message page; the Incidents page names the instance | An instance that had to be asked did not answer, so nobody can tell who waits. | Look at the Incidents page, or send once more. | [Incidents: Steps the engine fails to carry out](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#steps-the-engine-fails-to-carry-out) |

### Messages, Signals and Timer starts

| Code | Where you see it | What it means | What to do | Read more |
|---|---|---|---|---|
| `host.population.historyBudget` | The result of a sent Message or Signal; server log | The search for receivers is more than the entrance can write at once. | Narrow the search. | [Messages: Correlated Messages of a version](BPM-PLATFORM-MESSAGE-INGRESS-SPEC.md#correlated-messages-of-a-version) |
| `host.population.fanOutCapacity` | The result of a sent Message or Signal; server log | A Message or Signal reaches more receivers than the engine serves. | Reach fewer at once: name the instance for a Message, or give each group's Signal a name of its own. | [Lifecycle: Workflow-chain capacity](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#workflow-chain-capacity) |
| `host.population.deploymentLost` | Message answers, Timer dates, a Call; server log | Temporal no longer holds a deployed version that may be needed. | Deploy that process again, then send again. | [Lifecycle: Lost deployments](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#lost-deployments) |
| `host.population.timerLedgerCapacity` | Server log | The record of started Timer dates of one start has too many gaps. | Start the process by hand if the date still counts, and give the line to whoever maintains the engine. | [Lifecycle: Population command records](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#population-command-records) |
| `host.population.timerOccurrenceClosed` | The record of a Timer start | A date was already started or passed over, and which is no longer known, so nothing starts. | Look in the list of Process instances for one of this date; if there is none, start one by hand. | [Lifecycle: Population command records](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#population-command-records) |

### A start or an instance is refused or stops

| Code | Where you see it | What it means | What to do | Read more |
|---|---|---|---|---|
| `host.population.instanceIdentityInUse` | A start is refused | An instance with this identifier runs that the entrance did not start. | Give the line to whoever maintains the engine. | [Lifecycle: Population command records](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#population-command-records) |
| `host.population.instanceIdentityBound` | A start is refused | The instance identifier is longer than the deployments allow. | Start it again under a shorter instance identifier. | [Lifecycle: Workflow-chain capacity](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#workflow-chain-capacity) |
| `host.population.configurationConflict` | A request is refused; server log | A caller's engine settings differ from those the entrance was begun with. | Another release made the entrance: run that release, or begin with a new engine and empty storage. | [Lifecycle: Population command records](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#population-command-records) |
| `host.population.registrationCapacity` | A start is refused | No room for one more instance that waits for a Message or a Signal. | Watch the Incidents page: it warns from 80 percent. Only an instance that ends surely makes room. | [Incidents: Steps the engine fails to carry out](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#steps-the-engine-fails-to-carry-out) |
| `host.population.addressKeyCapacity` | A start or step is refused | The engine holds as many Message keys as it can. | Watch the Incidents page: it warns from 80 percent. Only an instance that ends surely makes room. | [Incidents: Steps the engine fails to carry out](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#steps-the-engine-fails-to-carry-out) |
| `host.population.registryShardFull` | A start is refused | One part of the register of waiting instances is full. | Only an instance that ends surely makes room, as when [too many wait](OPERATIONS-SPEC.md#too-many-instances-wait). | [Lifecycle: Workflow-chain capacity](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#workflow-chain-capacity) |
| `host.population.registrationSuperseded` | The instance stops | An earlier life of its identifier left a later entry (it was ended outside the engine, or Reset). | It can never go on: [start the work again](OPERATIONS-SPEC.md#the-engine-stopped-an-instance). | [Lifecycle: Repeated inputs](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#repeated-inputs) |

### A deployment is refused or keeps waiting

| Code | Where you see it | What it means | What to do | Read more |
|---|---|---|---|---|
| `host.population.deploymentCapacity` | Definitions page, as a refused or waiting version; server log | The installation has taken 4,096 deployments. The server warns from four fifths. | New versions need an installation with an engine and storage of its own. | [Incidents: How many deployments an engine takes](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#how-many-deployments-an-engine-takes) |
| `host.population.deploymentRequestIdBound` | Definitions page, as a refused or waiting version; server log | The identifier of the deployment request is over 255 bytes. | Give the line to whoever maintains the engine. | [Lifecycle: Workflow-chain capacity](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#workflow-chain-capacity) |
| `host.population.deploymentDigestBound` | Definitions page, as a refused or waiting version; server log | The checksum of the deployment is over 64 bytes. | Give the line to whoever maintains the engine. | [Lifecycle: Workflow-chain capacity](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#workflow-chain-capacity) |
| `host.population.processKeyBound` | Definitions page, as a refused or waiting version; server log | A process key is over 255 bytes. | Give the process a shorter id in the model. | [Lifecycle: Workflow-chain capacity](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#workflow-chain-capacity) |
| `host.population.messageStartNameBound` | Definitions page, as a refused or waiting version; server log | The name of a Message that starts a process is over 255 bytes. | Give the Message that starts the process a shorter name. | [Guide for CIB Seven users: How many Messages and processes](CIB-SEVEN-MIGRATION-GUIDE.md#how-many-messages-and-processes) |
| `host.population.deploymentKeysBound` | Definitions page, as a refused or waiting version; server log | One file holds more than 16 processes. | Divide it into several files. | [Guide for CIB Seven users: How many Messages and processes](CIB-SEVEN-MIGRATION-GUIDE.md#how-many-messages-and-processes) |
| `host.population.deploymentMessageStartsBound` | Definitions page, as a refused or waiting version; server log | One process begins with more than 4 Messages. | Divide it into processes that call one common process. | [Guide for CIB Seven users: How many Messages and processes](CIB-SEVEN-MIGRATION-GUIDE.md#how-many-messages-and-processes) |
| `host.population.messageStartSubscribersBound` | Definitions page, as a refused or waiting version; server log | More than 64 processes would begin with one Message name. | Deploy a new version of one of them that does not begin with it, or use another Message name. | [Guide for CIB Seven users: How many Messages and processes](CIB-SEVEN-MIGRATION-GUIDE.md#how-many-messages-and-processes) |
| `host.population.deploymentRequestConflict` | Definitions page, as a refused or waiting version; server log | The same deployment request identifier came again with other content. | Give the line to whoever maintains the engine. | [Lifecycle: Population command records](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#population-command-records) |
| `host.population.registryKeysFull` | Definitions page, as a refused or waiting version; server log | The register of process keys and Message names has no room for this deployment. | Give the line to whoever maintains the engine. | [Lifecycle: Workflow-chain capacity](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#workflow-chain-capacity) |

## Settings

Every setting is an environment variable. A program that finds a missing or wrong setting does not start. The server and the recovery Worker ignore other names that begin with `PLATFORM_`, except unknown ones that begin with `PLATFORM_TEMPORAL_TLS` or `PLATFORM_TEMPORAL_API_KEY`; the engine Worker refuses every unknown name that begins with `BPMN_TEMPORAL_` or `BPMN_WORKER_`.

### Reaching Temporal: server and recovery Worker

| Setting | Program | Default | What it sets | Read more |
|---|---|---|---|---|
| `PLATFORM_TEMPORAL_ADDRESS` | server, recovery Worker | `127.0.0.1:7233` | Host and port of Temporal, without `https://` and without a path. | [Server: 2. Write the settings into a file](../platform/apps/server/README.md#2-write-the-settings-into-a-file) |
| `PLATFORM_TEMPORAL_TLS` | server, recovery Worker | `off` only while no address is set | `on` or `off`. It must be set once an address is set. | [Architecture: The connection to Temporal](ARCHITECTURE.md#the-connection-to-temporal) |
| `PLATFORM_TEMPORAL_TLS_CA_FILE` | server, recovery Worker | none | A file of certificates that Temporal's certificate is checked against. Only with TLS on. | [Architecture: The connection to Temporal](ARCHITECTURE.md#the-connection-to-temporal) |
| `PLATFORM_TEMPORAL_TLS_SERVER_NAME` | server, recovery Worker | none | The name expected in Temporal's certificate. Only with TLS on. | [Architecture: The connection to Temporal](ARCHITECTURE.md#the-connection-to-temporal) |
| `PLATFORM_TEMPORAL_TLS_CERT_FILE` | server, recovery Worker | none | Your own certificate, with its key file. Only with TLS on. | [Architecture: The connection to Temporal](ARCHITECTURE.md#the-connection-to-temporal) |
| `PLATFORM_TEMPORAL_TLS_KEY_FILE` | server, recovery Worker | none | The key of that certificate (RSA, Ed25519, P-256 or P-384). Only with TLS on. | [Architecture: The connection to Temporal](ARCHITECTURE.md#the-connection-to-temporal) |
| `PLATFORM_TEMPORAL_API_KEY_FILE` | server, recovery Worker | none | A file with the API key for Temporal. Only with TLS on. | [Architecture: The connection to Temporal](ARCHITECTURE.md#the-connection-to-temporal) |
| `PLATFORM_TEMPORAL_NAMESPACE` | server, recovery Worker | `default` | The Temporal Namespace. Must be the engine Worker's. | [Server: 2. Write the settings into a file](../platform/apps/server/README.md#2-write-the-settings-into-a-file) |
| `PLATFORM_TEMPORAL_TASK_QUEUE` | server, recovery Worker | `bpmn-semantic` | The Task Queue of the engine. Must be the engine Worker's; a wrong name is not noticed at the start. | [Server: 2. Write the settings into a file](../platform/apps/server/README.md#2-write-the-settings-into-a-file) |
| `PLATFORM_TEMPORAL_CONNECT_TIMEOUT_MS` | server, recovery Worker | 5000 | Milliseconds to wait for a connection. The recovery Worker takes at most 86,400,000. | [Server: 2. Write the settings into a file](../platform/apps/server/README.md#2-write-the-settings-into-a-file) |

### Reaching Temporal: engine Worker

| Setting | Program | Default | What it sets | Read more |
|---|---|---|---|---|
| `BPMN_TEMPORAL_ADDRESS` | engine Worker | none, required | Host and port of Temporal. | [Server: 2. Write the settings into a file](../platform/apps/server/README.md#2-write-the-settings-into-a-file) |
| `BPMN_TEMPORAL_TLS` | engine Worker | `off` only while no address is set | `on` or `off`. It must be set once an address is set. | [Architecture: The connection to Temporal](ARCHITECTURE.md#the-connection-to-temporal) |
| `BPMN_TEMPORAL_TLS_CA_FILE` | engine Worker | none | A file of certificates that Temporal's certificate is checked against. Only with TLS on. | [Architecture: The connection to Temporal](ARCHITECTURE.md#the-connection-to-temporal) |
| `BPMN_TEMPORAL_TLS_SERVER_NAME` | engine Worker | none | The name expected in Temporal's certificate. Only with TLS on. | [Architecture: The connection to Temporal](ARCHITECTURE.md#the-connection-to-temporal) |
| `BPMN_TEMPORAL_TLS_CERT_FILE` | engine Worker | none | Your own certificate, with its key file. Only with TLS on. | [Architecture: The connection to Temporal](ARCHITECTURE.md#the-connection-to-temporal) |
| `BPMN_TEMPORAL_TLS_KEY_FILE` | engine Worker | none | The key of that certificate (RSA, Ed25519, P-256 or P-384). Only with TLS on. | [Architecture: The connection to Temporal](ARCHITECTURE.md#the-connection-to-temporal) |
| `BPMN_TEMPORAL_API_KEY_FILE` | engine Worker | none | A file with the API key for Temporal. Only with TLS on. | [Architecture: The connection to Temporal](ARCHITECTURE.md#the-connection-to-temporal) |
| `BPMN_TEMPORAL_NAMESPACE` | engine Worker | none, required | The Temporal Namespace. | [Server: 2. Write the settings into a file](../platform/apps/server/README.md#2-write-the-settings-into-a-file) |
| `BPMN_TEMPORAL_TASK_QUEUE` | engine Worker | none, required | The Task Queue of the engine, at most 255 bytes. | [Server: 2. Write the settings into a file](../platform/apps/server/README.md#2-write-the-settings-into-a-file) |

### The engine Worker itself

| Setting | Program | Default | What it sets | Read more |
|---|---|---|---|---|
| `BPMN_WORKER_IDENTITY` | engine Worker | none, required | The name under which Temporal lists the Worker. | [Server: 2. Write the settings into a file](../platform/apps/server/README.md#2-write-the-settings-into-a-file) |
| `BPMN_RELEASE_REVISION` | server, recovery Worker, engine Worker | set in the image | The commit that the image was built from, for the line `starting`. Do not set it yourself: it would tell something else than what runs. | [Operations](OPERATIONS-SPEC.md) |
| `BPMN_WORKER_HEALTH_PORT` | engine Worker | none, required | The port of its health addresses, 1 to 65535. | [Server: 2. Write the settings into a file](../platform/apps/server/README.md#2-write-the-settings-into-a-file) |
| `BPMN_WORKER_SCRIPT_TIMEOUT_MS` | engine Worker | none, required | How long one Script may run, 1 to 55,000 milliseconds. | [Server: 2. Write the settings into a file](../platform/apps/server/README.md#2-write-the-settings-into-a-file) |
| `BPMN_WORKER_EFFECTS_JSON` | engine Worker | none, required | The service handlers of this installation, as a JSON array; none twice. | [Service handlers: Writing a handler](../packages/effect-handlers/README.md#writing-a-handler) |
| `TEMPORAL_DEBUG` | engine Worker, recovery Worker | not set | `1`, `t` or `true` switch off the watch that ends a hung process. It is Temporal's own name. | [Architecture: An engine Worker that hangs](ARCHITECTURE.md#an-engine-worker-that-hangs) |

### Where the platform keeps its data

| Setting | Program | Default | What it sets | Read more |
|---|---|---|---|---|
| `PLATFORM_STORAGE_MODE` | server | `local` | `local` keeps files in one directory; `shared` uses PostgreSQL. | [Server: Running the server](../platform/apps/server/README.md#running-the-server) |
| `PLATFORM_POSTGRESQL_RUNTIME_URL` | server, recovery Worker | none | The PostgreSQL database. Required in shared mode; refused by a server in local mode. | [Server: Running the server](../platform/apps/server/README.md#running-the-server) |
| `PLATFORM_POSTGRESQL_MIGRATION_URL` | migration | none, required | A `postgresql:` URL with a host, for the account that may change the schema. | [Migration: Running it](../platform/apps/postgresql-migrate/README.md#running-it) |
| `PLATFORM_DATA_DIRECTORY` | server | `.data/platform` | The directory of local mode's files. The files belong together. | [Backup guide: If a file of the local mode is damaged or missing](BACKUP-AND-RESTORE-GUIDE.md#if-a-file-of-the-local-mode-is-damaged-or-missing) |
| `PLATFORM_PROJECTION_MAX_AGE_MS` | server | none | How old a list may be before it says that it is old, in shared mode (required there, refused in local mode). Older ones are shown all the same, and exports are refused. | [Incidents: How old a list is](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#how-old-a-list-is) |

### Who may use the platform

| Setting | Program | Default | What it sets | Read more |
|---|---|---|---|---|
| `PLATFORM_IDENTITY` | server | `singleUser` in local mode; none in shared mode | `singleUser`: nobody signs in. `gateway`: a web server of yours signs people in (shared mode only). | [Server: Running the server](../platform/apps/server/README.md#running-the-server) |
| `PLATFORM_GATEWAY_SECRET_FILE` | server | none | A file of one or two lines, each at least 32 visible characters, that the gateway sends along. Only with `gateway`. | [Sign-in guide: 1. Set the platform up](SIGN-IN-GUIDE.md#1-set-the-platform-up) |
| `PLATFORM_GATEWAY_GROUPS_FORMAT` | server | none | How the gateway writes the groups: `json`, `,`, `;` or `\|`. Required with `gateway`. | [Sign-in guide: 1. Set the platform up](SIGN-IN-GUIDE.md#1-set-the-platform-up) |
| `PLATFORM_GATEWAY_PERSON_HEADER` | server | `Bpmn-Gateway-Person` | The header that names the person. | [Sign-in guide: 1. Set the platform up](SIGN-IN-GUIDE.md#1-set-the-platform-up) |
| `PLATFORM_GATEWAY_GROUPS_HEADER` | server | `Bpmn-Gateway-Groups` | The header that names the groups; another one than the person's. | [Sign-in guide: 1. Set the platform up](SIGN-IN-GUIDE.md#1-set-the-platform-up) |
| `PLATFORM_GATEWAY_SIGN_OUT_URL` | server | none | Where the page's sign-out leads: an address or a path with one leading slash. | [Sign-in guide: 1. Set the platform up](SIGN-IN-GUIDE.md#1-set-the-platform-up) |
| `PLATFORM_FAKE_ACTOR_ID` | server | `demo-user` | With `singleUser`, the one person everybody acts as. Refused with `gateway`. | [Human work: Current actor and authorization](BPM-PLATFORM-HUMAN-WORK-SPEC.md#current-actor-and-authorization) |
| `PLATFORM_FAKE_ACTOR_GROUPS_JSON` | server | `["reviewers","operators"]` | With `singleUser`, that person's groups. Refused with `gateway`. | [Human work: Current actor and authorization](BPM-PLATFORM-HUMAN-WORK-SPEC.md#current-actor-and-authorization) |
| `PLATFORM_OPERATIONS_GROUP_ID` | server | `operators` (required with `gateway`) | The group that may deploy and repair. | [Sign-in guide: 1. Set the platform up](SIGN-IN-GUIDE.md#1-set-the-platform-up) |

### The server's address and what it serves

| Setting | Program | Default | What it sets | Read more |
|---|---|---|---|---|
| `PLATFORM_HOST` | server | `127.0.0.1` | The address the server listens on. | [Server: Running the server](../platform/apps/server/README.md#running-the-server) |
| `PLATFORM_PORT` | server | 3000 | The port, 1 to 65535. | [Server: If a step fails](../platform/apps/server/README.md#if-a-step-fails) |
| `PLATFORM_PUBLIC_ORIGIN` | server | `http://<host>:<port>` | The web address people use. Required with `gateway`; changes from another address are refused. | [Sign-in guide: 1. Set the platform up](SIGN-IN-GUIDE.md#1-set-the-platform-up) |
| `PLATFORM_WEB_ASSET_DIRECTORY` | server | none: no pages | The built web pages to serve. The directory must exist and be readable. | [Server: Running the server](../platform/apps/server/README.md#running-the-server) |
| `PLATFORM_MAX_SOURCE_BYTES` | server, recovery Worker | 1,048,576 | The largest file a deployment may send, in bytes. | [Sign-in guide: 1. Set the platform up](SIGN-IN-GUIDE.md#1-set-the-platform-up) |

### What the engine runs for this platform

| Setting | Program | Default | What it sets | Read more |
|---|---|---|---|---|
| `PLATFORM_ENGINE_DEPLOYMENT_JSON` | server, recovery Worker | none, required | JSON with `profiles` and `servedRequirements` (`timers`, `messages`, `effects`, `userTasks`, `calls`, each true or false). | [Server: 2. Write the settings into a file](../platform/apps/server/README.md#2-write-the-settings-into-a-file) |
| `PLATFORM_TIMER_START_DEFAULT` | server | `active` | `active` or `held`: the setting for the timers of processes deployed for the first time. | [Scheduling: The setting of the installation](BPM-PLATFORM-DEFINITION-SCHEDULING-SPEC.md#the-setting-of-the-installation) |

### How much a list asks and shows

| Setting | Program | Default | What it sets | Read more |
|---|---|---|---|---|
| `PLATFORM_MAX_WORK_PROCESSES` | server | 100 | How many instances one look at the task list asks, in local mode. | [Incidents: How much a list covers](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#how-much-a-list-covers) |
| `PLATFORM_MAX_WORK_TASKS` | server | 500 | How many tasks a list shows, in both modes. | [Incidents: How much a list covers](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#how-much-a-list-covers) |

### The recovery Worker

| Setting | Program | Default | What it sets | Read more |
|---|---|---|---|---|
| `PLATFORM_RECOVERY_WORKER_ID` | recovery Worker | none, required | The name of this Worker, at most 1,024 bytes. | [Recovery Worker](../platform/apps/recovery-worker/README.md) |
| `PLATFORM_RECOVERY_WORKER_HEALTH_FILE` | recovery Worker | none: no file | A file by which a supervisor sees that the Worker runs. | [Recovery Worker: When it hangs](../platform/apps/recovery-worker/README.md#when-it-hangs) |
| `PLATFORM_PROJECTION_REFRESH_AFTER_MS` | recovery Worker | none, required | The pause between two looks at the running instances, 5,000 to 86,400,000 milliseconds. It decides how fresh the lists are. | [Incidents: How old a list is](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#how-old-a-list-is) |
| `PLATFORM_POSTGRESQL_MAX_CONNECTIONS` | recovery Worker | 16 | Database connections, 1 to 1000. | [Recovery Worker](../platform/apps/recovery-worker/README.md) |
| `PLATFORM_POSTGRESQL_CONNECTION_TIMEOUT_MS` | recovery Worker | 5000 | Longest wait for a database connection. | [Recovery Worker](../platform/apps/recovery-worker/README.md) |
| `PLATFORM_POSTGRESQL_IDLE_TIMEOUT_MS` | recovery Worker | 30000 | When an unused connection is closed. | [Recovery Worker](../platform/apps/recovery-worker/README.md) |
| `PLATFORM_POSTGRESQL_QUERY_TIMEOUT_MS` | recovery Worker | 5000 | Longest wait of the program for a query. | [Recovery Worker](../platform/apps/recovery-worker/README.md) |
| `PLATFORM_POSTGRESQL_STATEMENT_TIMEOUT_MS` | recovery Worker | 5000 | Longest run of a statement in the database. | [Recovery Worker](../platform/apps/recovery-worker/README.md) |
| `PLATFORM_POSTGRESQL_LOCK_TIMEOUT_MS` | recovery Worker | 2000 | Longest wait for a lock. | [Recovery Worker](../platform/apps/recovery-worker/README.md) |
| `PLATFORM_POSTGRESQL_IDLE_IN_TRANSACTION_TIMEOUT_MS` | recovery Worker | 5000 | Longest pause inside a transaction. | [Recovery Worker](../platform/apps/recovery-worker/README.md) |
| `PLATFORM_RECOVERY_CANDIDATE_LIMIT` | recovery Worker | 1000 | How many items one round looks at, 1 to 1000, at least the batch size. | [Recovery Worker](../platform/apps/recovery-worker/README.md) |
| `PLATFORM_RECOVERY_BATCH_SIZE` | recovery Worker | 100 | How many items one round takes, 1 to 1000. | [Recovery Worker](../platform/apps/recovery-worker/README.md) |
| `PLATFORM_RECOVERY_LEASE_DURATION_MS` | recovery Worker | 30000 | How long a taken item belongs to one Worker; more than the item deadline. After a Worker was killed its items wait this long. | [Recovery Worker](../platform/apps/recovery-worker/README.md) |
| `PLATFORM_RECOVERY_ITEM_DEADLINE_MS` | recovery Worker | 10000 | How long one item may take; less than the lease. | [Recovery Worker: Stopping it](../platform/apps/recovery-worker/README.md#stopping-it) |
| `PLATFORM_RECOVERY_RETRY_DELAY_MS` | recovery Worker | 1000 | The first pause before a failed item is tried again. | [Recovery Worker](../platform/apps/recovery-worker/README.md) |
| `PLATFORM_RECOVERY_CONCURRENCY_PER_FAMILY` | recovery Worker | 1 | Items of one kind worked on at once, 1 to 1000. | [Recovery Worker](../platform/apps/recovery-worker/README.md) |
| `PLATFORM_RECOVERY_READINGS_AT_ONCE` | recovery Worker | 4, or the concurrency if higher | Instances read at once, 1 to 1000. | [Recovery Worker](../platform/apps/recovery-worker/README.md) |
| `PLATFORM_RECOVERY_QUESTIONS_AT_MOST` | recovery Worker | 20 times the readings at once | Questions to the engine under way at most, up to 20,000. | [Recovery Worker](../platform/apps/recovery-worker/README.md) |
| `PLATFORM_RECOVERY_POLLING_DELAY_MS` | recovery Worker | 250 | The pause when there is nothing to do. | [Recovery Worker](../platform/apps/recovery-worker/README.md) |
| `PLATFORM_RECOVERY_AUDIT_BATCH_SIZE` | recovery Worker | 100 | History entries copied at once, 1 to 1000. | [Recovery Worker](../platform/apps/recovery-worker/README.md) |
| `PLATFORM_RECOVERY_MAX_WORK_TASKS_PER_PROCESS` | recovery Worker | 1000 | Open tasks read of one instance, 1 to 10,000. | [Recovery Worker](../platform/apps/recovery-worker/README.md) |
| `PLATFORM_RECOVERY_MAX_INCIDENTS_PER_PROCESS` | recovery Worker | 1000 | Incidents read of one instance, 1 to 10,000. | [Recovery Worker](../platform/apps/recovery-worker/README.md) |

## Lines in the log

Most lines are JSON with an `event`. Search for the event first. A line with a fixed sentence under `error.message` is listed by how that sentence begins; the sentence itself says more. A few lines are plain text and are listed by words they hold. A program that finds a wrong setting writes a sentence that names it. Lines that Temporal's software, Node.js or your own service handlers write are not listed.

### Events

| Event | Program | When | What to do | Read more |
|---|---|---|---|---|
| `starting` | server, recovery Worker, engine Worker | At each start, once the settings are read. `revision` is the commit that the image was built from, `null` where the build did not say it. | Compare it between the parts: all must be of one release. | [Operations: Who asks which address](OPERATIONS-SPEC.md) |
| `serverFailure` | server | The server could not start or close; it ends with 1. | Read `message` and `error`. | [Server: Running the server](../platform/apps/server/README.md#running-the-server) |
| `nobodyIsOperator` | server | At the start, in single-user mode: the one person is in no operations group. | If somebody should deploy or repair, change the groups. | [Human work: Current actor and authorization](BPM-PLATFORM-HUMAN-WORK-SPEC.md#current-actor-and-authorization) |
| `internalFailure` | server | A request failed unexpectedly (500, or 503 for a list or history). | Read `error`; a sentence there is in the table below. | [Server: Running the server](../platform/apps/server/README.md#running-the-server) |
| `serviceFailure` | server | Work outside one request failed; `family` says which. The same failure once in 5 minutes. | Read `error`. | [Server: Running the server](../platform/apps/server/README.md#running-the-server) |
| `completionRefused` | server, recovery Worker | The engine refused the completion of a task; once for each action. | Nothing by itself: the person is told, and may name the action to you. | [Human work: Completion lifecycle](BPM-PLATFORM-HUMAN-WORK-SPEC.md#completion-lifecycle) |
| `engineRecorded` | server, recovery Worker | The platform met the engine that its store belongs to, for the first time. | Check that it is the right engine before the first deployment. | [Incidents: The lines of the log](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#the-lines-of-the-log) |
| `engineOther` | server, recovery Worker | Temporal shows another engine than the one the store belongs to. | Check the address, Namespace and Task Queue, and deploy or start nothing before they are right. | [Incidents: The lines of the log](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#the-lines-of-the-log) |
| `recoveryFailure` | recovery Worker | A step failed and is tried again, once in 5 minutes for the same failure; or, with `reason`, an item is given up for good; or, with `claims`, an earlier attempt ended without a word. | Read `error` or `reason`. For an item given up, see the link. | [Recovery Worker: Items given up for good](../platform/apps/recovery-worker/README.md#items-given-up-for-good) |
| `recoverySummary` | recovery Worker | Counts of the work done, at most every 5 minutes, on standard output. | Nothing. | [Recovery Worker: What the Worker writes](../platform/apps/recovery-worker/README.md#what-the-worker-writes) |
| `recoveryWorkerFailure` | recovery Worker | The Worker ends with 1. | Read `error` and its `cause`. | [Recovery Worker: What the Worker writes](../platform/apps/recovery-worker/README.md#what-the-worker-writes) |
| `migrationFailure` | migration | A migration failed and changed nothing. | Correct the cause and run it again. | [Migration: When the command fails](../platform/apps/postgresql-migrate/README.md#when-the-command-fails) |

### Connecting and starting

| Message begins with | What to do | Read more |
|---|---|---|
| The connection to the engine failed… | Check that Temporal runs and the address is right, then the TLS settings, certificates and API key. | [Architecture: The connection to Temporal](ARCHITECTURE.md#the-connection-to-temporal) |
| The shared database does not have the schema epoch… | Run the migrations of this release, or start the release that the database belongs to. | [Migration: Running it](../platform/apps/postgresql-migrate/README.md#running-it) |
| The shared database did not answer the readiness check… | Check `PLATFORM_POSTGRESQL_RUNTIME_URL` and that the migrations have run. | [Server: Who watches the server](../platform/apps/server/README.md#who-watches-the-server) |
| The shared database is not PostgreSQL 18… | Use PostgreSQL 18. | [Server: Running the server](../platform/apps/server/README.md#running-the-server) |
| No recovery Worker has read anything… | Right after the first start or an update it ends by itself. If it stays, check that the recovery Worker runs with the same database. | [Shared storage: Projection-backed read contract](BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md#projection-backed-read-contract) |
| The local definitions database does not have… | Keep the old data directory and set a new, empty one. | [Backup guide: If a file of the local mode is damaged or missing](BACKUP-AND-RESTORE-GUIDE.md#if-a-file-of-the-local-mode-is-damaged-or-missing) |
| The local incident audit database does not have… | Keep the old data directory and set a new, empty one. | [Backup guide: If a file of the local mode is damaged or missing](BACKUP-AND-RESTORE-GUIDE.md#if-a-file-of-the-local-mode-is-damaged-or-missing) |
| The local Operate database does not have… | Keep the old data directory and set a new, empty one. | [Backup guide: If a file of the local mode is damaged or missing](BACKUP-AND-RESTORE-GUIDE.md#if-a-file-of-the-local-mode-is-damaged-or-missing) |
| The local Work audit database does not have… | Keep the old data directory and set a new, empty one. | [Backup guide: If a file of the local mode is damaged or missing](BACKUP-AND-RESTORE-GUIDE.md#if-a-file-of-the-local-mode-is-damaged-or-missing) |
| The local Work database does not have… | Keep the old data directory and set a new, empty one. | [Backup guide: If a file of the local mode is damaged or missing](BACKUP-AND-RESTORE-GUIDE.md#if-a-file-of-the-local-mode-is-damaged-or-missing) |
| A file of the local data directory is damaged… | Stop the server, the Worker and Temporal, replace or delete no single file, check the disk, and follow the backup guide. | [Backup guide: If a file of the local mode is damaged or missing](BACKUP-AND-RESTORE-GUIDE.md#if-a-file-of-the-local-mode-is-damaged-or-missing) |
| A file of the local data directory is missing or empty… | Put back a copy of the whole directory, or keep the old one and set a new, empty one. | [Backup guide: If a file of the local mode is damaged or missing](BACKUP-AND-RESTORE-GUIDE.md#if-a-file-of-the-local-mode-is-damaged-or-missing) |

### The engine and the requests to it

| Message begins with | What to do | Read more |
|---|---|---|
| The engine has no population for… | Check the address first. Where no version was ever registered, run the engine Worker's command `create-population`; else make no new engine, and put back Temporal and the platform database together, the platform's from the older backup ([how](OPERATIONS-SPEC.md#you-back-up-or-restore)). | [Incidents: The engine of this environment](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#the-engine-of-this-environment) |
| The engine's population was made by another version… | Begin with a fresh population and empty storage of the platform. | [Migration: What an update replaces](../platform/apps/postgresql-migrate/README.md#what-an-update-replaces) |
| The engine's population stands because… | Temporal shows the reason at the pending Activity of the population's Workflow. Do not complete it by hand. | [Lifecycle: What the ingress says of itself](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#what-the-ingress-says-of-itself) |
| The engine has taken all deployments… | New versions need an installation with an engine and storage of its own. | [Incidents: How many deployments an engine takes](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#how-many-deployments-an-engine-takes) |
| The engine has taken at least four fifths… | Deploy only files that changed, and plan another installation. | [Incidents: How many deployments an engine takes](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#how-many-deployments-an-engine-takes) |
| PLATFORM_ENGINE_DEPLOYMENT_JSON does not hold… | Name the profile in that setting again. | [Server: 2. Write the settings into a file](../platform/apps/server/README.md#2-write-the-settings-into-a-file) |
| The engine gave no answer to a question… | Check that the engine runs with a Worker; for an instance, look in Temporal whether its Workflow fails again and again. | [Server: Running the server](../platform/apps/server/README.md#running-the-server) |
| A request got no answer in time… | Check that the engine runs with a Worker. The work may still take effect. | [Server: Running the server](../platform/apps/server/README.md#running-the-server) |
| A start was answered with startUndecided… | Check that the engine runs with a Worker. If it stays, see the link before you start anew. | [Server: A start whose outcome stays unknown](../platform/apps/server/README.md#a-start-whose-outcome-stays-unknown) |
| A stored start could not be sent… | Nothing was sent; the start stays stored and is asked again. | [Human work: Selected account](BPM-PLATFORM-HUMAN-WORK-SPEC.md#selected-account) |

### Deployments and versions

| Message begins with | What to do | Read more |
|---|---|---|
| The engine cannot take a saved definition version… | Open the version on the page Definitions: it says why and what to deploy. | [Incidents: Versions lost with the database](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#versions-lost-with-the-database) |
| The engine could not decide a definition version's registration… | The version stays pending; the next deployment of the process or recovery asks again. | [Server: Running the server](../platform/apps/server/README.md#running-the-server) |
| A definition version's registration got no answer… | Check that the engine runs with a Worker. | [Server: Running the server](../platform/apps/server/README.md#running-the-server) |
| The engine did not tell in time which definition versions… | Check that the engine runs with a Worker, then deploy again. | [Server: Running the server](../platform/apps/server/README.md#running-the-server) |
| This release cannot read what the platform stored of the definition… | Follow the backup guide. | [Backup guide: If a single record cannot be read](BACKUP-AND-RESTORE-GUIDE.md#if-a-single-record-cannot-be-read) |
| A file of the definition version that entry names… | Deploy the same files again, which repairs them. That makes a new version, which is in use at once and ends the timer of the one before, so read first what to choose for the timer and what to deploy after it. | [Backup guide: Repairing a stored file](BACKUP-AND-RESTORE-GUIDE.md#repairing-a-stored-file) |
| A stored file of a definition version did not fit… | This file is repaired. The deployment made a new version: if its files were not those of the newest, deploy the newest again. Check the disk and look at the other versions. | [Backup guide: If a single record cannot be read](BACKUP-AND-RESTORE-GUIDE.md#if-a-single-record-cannot-be-read) |
| The platform cannot read to which process a stored definition… | Follow the backup guide; it does not end by itself. | [Backup guide: Bringing a waiting version on](BACKUP-AND-RESTORE-GUIDE.md#bringing-a-waiting-version-on) |
| Names of steps could not be read… | Bring the database and the file store back; a damaged or missing file is put right by [deploying the same files again](BACKUP-AND-RESTORE-GUIDE.md#repairing-a-stored-file), which makes a new version and ends the timer of the one before. | [Backup guide: If a single record cannot be read](BACKUP-AND-RESTORE-GUIDE.md#if-a-single-record-cannot-be-read) |

### Lists and pages that are incomplete or old

| Message begins with | What to do | Read more |
|---|---|---|
| Business keys of instances could not be read… | Nothing else is missing; tasks can be worked on. | [Human work: Finding a task](BPM-PLATFORM-HUMAN-WORK-SPEC.md#finding-a-task) |
| The incidents of a Process instance cannot be read… | After an update it ends by itself; otherwise follow the backup guide. | [Backup guide: If a single record cannot be read](BACKUP-AND-RESTORE-GUIDE.md#if-a-single-record-cannot-be-read) |
| The open tasks of a Process instance cannot be read… | After an update it ends by itself; otherwise follow the backup guide. | [Backup guide: If a single record cannot be read](BACKUP-AND-RESTORE-GUIDE.md#if-a-single-record-cannot-be-read) |
| Two attempts in a row to read a Process instance… | Find why the recovery Worker ended, as for want of memory, and look at the instance in Temporal. | [Recovery Worker: What the Worker writes](../platform/apps/recovery-worker/README.md#what-the-worker-writes) |
| The stored record of the Process instance cannot be read or contradicts itself… | Follow [If a single record cannot be read](BACKUP-AND-RESTORE-GUIDE.md#if-a-single-record-cannot-be-read). | [Incidents: Instances a list could not read](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#instances-a-list-could-not-read) |
| Temporal has no room for another question… | See who else asks Temporal's list of instances, and raise `frontend.namespaceRPS.visibility` of Temporal. | [Recovery Worker](../platform/apps/recovery-worker/README.md) |
| Temporal gives its list of running instances… | See what keeps Temporal's store or the database busy; with very many instances set `PLATFORM_PROJECTION_MAX_AGE_MS` higher. | [Incidents: How old a list is](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#how-old-a-list-is) |
| What the engine told of a Process instance could not be worked up… | Report it to the maintainers with the file of the model. | [Incidents: How much a list covers](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#how-much-a-list-covers) |
| The record for the operations or the one for the tasks… | Follow the backup guide. | [Backup guide: If a single record cannot be read](BACKUP-AND-RESTORE-GUIDE.md#if-a-single-record-cannot-be-read) |
| The confirmed start of a Process instance cannot be read… | Check the disk; in local mode stop the server and copy the data directory. | [Backup guide: If records of instances are lost](BACKUP-AND-RESTORE-GUIDE.md#if-records-of-instances-are-lost) |
| This release cannot read what the search for instances… | Follow the backup guide. | [Backup guide: If a single record cannot be read](BACKUP-AND-RESTORE-GUIDE.md#if-a-single-record-cannot-be-read) |
| The platform cannot read what it stored of a release… | Follow the backup guide. The release took place. | [Backup guide: If a single record cannot be read](BACKUP-AND-RESTORE-GUIDE.md#if-a-single-record-cannot-be-read) |
| An attempt at this item ended without a word… | The one that has this line again and again is the one to look at: find why the Worker ended or why writes failed. | [Recovery Worker: What the Worker writes](../platform/apps/recovery-worker/README.md#what-the-worker-writes) |
| Records of Process instances are gone… | Have them recorded again as the backup guide says. | [Backup guide: If records of instances are lost](BACKUP-AND-RESTORE-GUIDE.md#if-records-of-instances-are-lost) |
| The program could not read a stored record that may be sound… | Repair nothing in the database; report the line. | [Backup guide: If a single record cannot be read](BACKUP-AND-RESTORE-GUIDE.md#if-a-single-record-cannot-be-read) |
| Who started process instances could not be read… | Nothing else is missing. | [Backup guide: What comes back by itself, and what never does](BACKUP-AND-RESTORE-GUIDE.md#what-comes-back-by-itself-and-what-never-does) |
| Which steps of a Process instance wait for a Worker… | If the line keeps coming, report it with the file of the model. | [Incidents: Steps that are due and wait](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#steps-that-are-due-and-wait) |
| The step counts that the platform stored… | Check the disk of the database and copy it as it is now. | [Backup guide: If a single record cannot be read](BACKUP-AND-RESTORE-GUIDE.md#if-a-single-record-cannot-be-read) |
| The engine cannot continue the retained execution history… | Give the line to whoever maintains the engine. | [Incidents: Incomplete histories](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#incomplete-histories) |
| The engine does not know a Process instance whose history… | Check that the address and Namespace are those of before. | [Incidents: Instances Temporal does not know](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#instances-temporal-does-not-know) |
| The engine does not know an ended Process instance whose steps… | Nothing: after an hour the steps are marked as missing. | [Incidents: Incomplete histories](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#incomplete-histories) |
| The retained step history of the Process instance… | Give the line to whoever maintains the engine. | [Incidents: Incomplete histories](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#incomplete-histories) |

### The action history

| Message begins with | What to do | Read more |
|---|---|---|
| Entries of the action history are damaged… | Check the disk of the database, repair nothing by hand, and follow the backup guide. | [Backup guide: When entries of the action history are damaged](BACKUP-AND-RESTORE-GUIDE.md#when-entries-of-the-action-history-are-damaged) |
| The action history does not agree… | Follow the backup guide. | [Backup guide: If a single record cannot be read](BACKUP-AND-RESTORE-GUIDE.md#if-a-single-record-cannot-be-read) |
| The database took longer over a look… | If it passes, the database was busy; if it stays, see the page Incidents. | [Backup guide: How long the action history takes](BACKUP-AND-RESTORE-GUIDE.md#how-long-the-action-history-takes) |
| The recovery Worker had not copied an action… | Check that the recovery Worker runs and what it reports. | [Backup guide: The second copy of who acted](BACKUP-AND-RESTORE-GUIDE.md#the-second-copy-of-who-acted) |
| The platform cannot read an event that it has stored… | Follow the backup guide. | [Backup guide: If a single record cannot be read](BACKUP-AND-RESTORE-GUIDE.md#if-a-single-record-cannot-be-read) |

### Deletion of ended instances

Nothing is deleted in this release, so neither line comes yet.

| Message begins with | What to do | Read more |
|---|---|---|
| The data of an ended Process instance could not be deleted… | Read `step` and the code in `cause`. 57014 means that the database took too long: look at its disk. If the same line comes again, report it. All others go on. | [Recovery Worker: What the Worker writes](../platform/apps/recovery-worker/README.md#what-the-worker-writes) |
| An entry of the action history about an ended Process instance has the number… | The instance stays, and that does not end by itself. Look in the action history which of its two records is damaged, and report it. | [Incidents: Deletion of ended instances](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#deletion-of-ended-instances) |

### Planned starts and timers

| Message begins with | What to do | Read more |
|---|---|---|
| The Workflow that was to fire a planned start… | See the reason in Temporal; after its time remove the start and plan another if wanted. | [Scheduling: Persistent lifecycle](BPM-PLATFORM-DEFINITION-SCHEDULING-SPEC.md#persistent-lifecycle) |
| Temporal holds nothing that tells whether a planned start fired… | Look whether somebody deleted it or Temporal lost data; then remove the start. | [Scheduling: Persistent lifecycle](BPM-PLATFORM-DEFINITION-SCHEDULING-SPEC.md#persistent-lifecycle) |
| Another installation of this software… | Delete the other Schedule in Temporal only if its installation runs no more. Give each installation a Namespace of its own, or different start IDs. | [Scheduling: Taken Schedule ID](BPM-PLATFORM-DEFINITION-SCHEDULING-SPEC.md#taken-schedule-id) |
| What the platform has stored of a planned start… | Undo a change or pause of its Schedule in Temporal and refresh the start. | [Scheduling: Not as stored](BPM-PLATFORM-DEFINITION-SCHEDULING-SPEC.md#not-as-stored) |
| A planned start is stored and does not stand… | Compare `PLATFORM_ENGINE_DEPLOYMENT_JSON` with what the version's steps use. | [Scheduling: Not as stored](BPM-PLATFORM-DEFINITION-SCHEDULING-SPEC.md#not-as-stored) |
| The timer of a definition version has a date… | Open Operations, Timers. | [Scheduling: Dates without an instance](BPM-PLATFORM-DEFINITION-SCHEDULING-SPEC.md#dates-without-an-instance) |

### Sign-in and refused requests

| Message begins with | What to do | Read more |
|---|---|---|
| A request was refused because the gateway named no groups… | Make the gateway send the groups header for everybody, in the configured format. | [Sign-in guide: When people cannot work](SIGN-IN-GUIDE.md#when-people-cannot-work) |
| A request was refused because the gateway named no person… | Make the gateway send a readable name. | [Sign-in guide: When people cannot work](SIGN-IN-GUIDE.md#when-people-cannot-work) |
| A request was refused because it does not carry the secret… | Make the gateway send the secret that the server read at its start. | [Sign-in guide: When people cannot work](SIGN-IN-GUIDE.md#when-people-cannot-work) |
| A request was refused because one of the headers… | The gateway must remove these headers from what visitors send. | [Sign-in guide: When people cannot work](SIGN-IN-GUIDE.md#when-people-cannot-work) |
| A request was refused because its address… | Nothing if it is a scanner. A proxy of yours that passes on a whole URL sends such requests too. | [Server: Running the server](../platform/apps/server/README.md#running-the-server) |
| A request was refused because of its method TRACE… | Nothing; scanners send such requests. | [Server: Running the server](../platform/apps/server/README.md#running-the-server) |

### Plain lines

| Line holds | Program | When | What to do | Read more |
|---|---|---|---|---|
| This engine Worker keeps up to | engine Worker | At the start: how many Workflows it keeps in memory. | Nothing. | [Architecture: The memory of an engine Worker](ARCHITECTURE.md#the-memory-of-an-engine-worker) |
| Evaluation BPMN Worker failed | engine Worker | It ends with 1. | Read the rest of the line; correct the setting or cause. | [Architecture: The memory of an engine Worker](ARCHITECTURE.md#the-memory-of-an-engine-worker) |
| hangs and ends itself | engine Worker, recovery Worker | Its main thread stood for 60 seconds. | Only if it repeats. Start it again where nothing restarts it. | [Architecture: An engine Worker that hangs](ARCHITECTURE.md#an-engine-worker-that-hangs) |
| still hangs: it is the first process | engine Worker, recovery Worker | The same, in a container without an init process. | Restart the container. | [Architecture: An engine Worker that hangs](ARCHITECTURE.md#an-engine-worker-that-hangs) |
| is no longer watched | engine Worker, recovery Worker | The watching thread failed: a hang is not noticed. | Restart the program; if the line comes back, give it to whoever maintains the engine. | [Architecture: An engine Worker that hangs](ARCHITECTURE.md#an-engine-worker-that-hangs) |
| The engine cannot carry out a step of the Workflow | engine Worker | An instance cannot be continued by this release, or a step of it failed. | Terminate nothing. If the release was changed since the instance began, go back to the one before; else ask whoever maintains the engine. | [Server: An instance that does not answer](../platform/apps/server/README.md#an-instance-that-does-not-answer) |
| An instance takes longer to be rebuilt | engine Worker | A long history is rebuilt. | Wait; act only if it repeats for hours. | [Server: An instance that does not answer](../platform/apps/server/README.md#an-instance-that-does-not-answer) |
| Temporal does not say whether an instance that waits | engine Worker | Once. | Check that Temporal answers the engine Worker; the line's `cause` says what failed. | [Lifecycle: One rebuild at a time](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#one-rebuild-at-a-time) |
| An instance runs a program whose check did not finish | engine Worker | A model could not be checked again. | Give the line to whoever maintains the engine. | [Lifecycle: Verdict before the Workflow](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#verdict-before-the-workflow) |
| V8 ended the process of an admission | engine Worker | Once for a failed check of Node.js itself; the repeat answered. | Nothing: the repeated check answered. If the line comes often, give it to whoever maintains the engine. | [Lifecycle: Verdict before the Workflow](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#verdict-before-the-workflow) |
| a handler's errors ended one run | engine Worker | A service handler failed. | Look at the Incidents page; the text of the error is in this log only. | [Lifecycle: Errors a handler throws](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#errors-a-handler-throws) |
| a Script failed | engine Worker | A Script threw or ran out of its limit. | Look at the Incidents page. | [Incidents: Why a Script stopped](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#why-a-script-stopped) |
| a step is held | engine Worker | A step is held. | Look at the Incidents page. | [Incidents: Held steps](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#held-steps) |
| a full instance refused a Message or a Signal | engine Worker | An instance whose history is full was passed over. | Send a refused Message again under a new command identifier once the instance's service step has answered. | [Lifecycle: Workflow-chain capacity](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#workflow-chain-capacity) |
| an instance did not answer and was passed over | engine Worker | A Signal passed over a silent instance, which may have missed it. | Look at the Incidents page. | [Server: An instance that does not answer](../platform/apps/server/README.md#an-instance-that-does-not-answer) |
| more instances did not answer | engine Worker | The same, for more instances than are named. | Look at the Incidents page. | [Server: An instance that does not answer](../platform/apps/server/README.md#an-instance-that-does-not-answer) |
| where the causes of the Activity's failure arose | engine Worker | Beside a failed action of the entrance. | Give the line to whoever maintains the engine. | [Lifecycle: What the ingress says of itself](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#what-the-ingress-says-of-itself) |
| a closed chain answered no Query | engine Worker | An ended instance was asked and its stored records answered instead. | Nothing: Temporal's records answered in its place. | [Lifecycle: Publication of earlier Runs](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#publication-of-earlier-runs) |
| an instance does not say which Signals it threw | engine Worker | Its history is read instead. | Nothing, for this line alone. | [Server: An instance that does not answer](../platform/apps/server/README.md#an-instance-that-does-not-answer) |
| Temporal holds an instance no more whose Signals | engine Worker | The instance is gone from Temporal; Signals not delivered before are lost. | Give the line to whoever maintains the engine. | [Lifecycle: Deleting a closed Workflow](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#deleting-a-closed-workflow) |
| PostgreSQL migrations are applied | migration | The migration succeeded. | Nothing. | [Migration: Running it](../platform/apps/postgresql-migrate/README.md#running-it) |

## Times

Group by what you are waiting for. "Can you set it?" names the setting where there is one. The last column names the constant in the code, for whoever asks the maintainers. Where a time is computed from others, the column "How long" says `computed`.

### A request or a page is waiting

| What waits or ends | How long | What you see | Can you set it? | Constant |
|---|---|---|---|---|
| The server's answer to a request | 30 s | An answer at the latest; else 500, "got no answer in time, may still take effect". | No | `defaultAnswerLimitMs` |
| The part of it that a question to the engine gets | 24 s | You are told what is known by then, mostly with 503. | No | — |
| A page waiting for the server | 45 s | The page cannot say what became of the request. | No | `silenceLimitMs` |
| A deployment waiting for the engine's check of the model | 21 s | The version stays pending. | No | `admissionWaitMs` |
| The question which versions the engine has | 5 s | 503 `engineVersionsUnavailable`; nothing is stored. | No | `engineAskedMs` |
| All versions are told by | 27 s | Part of the deployment's answer. | No | `engineToldByMs` |
| A deployment is answered by | 29 s | 409 `versionPending` if the engine has not answered. | No | `defaultAnsweredByMs` |
| Asking how many processes begin with a Message name | 5 s | The deployment goes on without the answer. | No | `startersWaitMs` |
| Tries of a version that the engine had no room for | 250 ms, 500 ms, 1 s, 2 s, 4 s | A local server's start waits that long; then the version is pending. | No | `registrationRetryDelaysMs` |
| Send the same start again after `startUndecided` | 5 s | The `Retry-After` of the answer. | No | `undecidedStartRetrySeconds` |
| Send again after an unanswered question | 5 s | The `Retry-After` of the answer. | No | `unansweredRetrySeconds` |
| Send a correlated Message again | 5 s | The `Retry-After` of the answer. | No | `correlatedMessageRetrySeconds` |
| Send a Message or Signal by name again | 5 s | The `Retry-After` of the answer. | No | `sendAgainSeconds` |
| A completion belongs to its sender | 1 min | Afterwards the recovery Worker takes it over; the task shows the action as under way. | No | `submissionOwnedMs` |
| A request meets an instance's run that is closing | 100 ms, 200 ms, 400 ms, 800 ms, 1,600 ms, 14 × 2 s | About half a minute in all, then `host.chain.movedOn`. | No | `closingWaitsMs` |
| A delivery meets a run that is about to move on | 250 ms, 500 ms, 1 s | The Message or Signal, and every other command, waits meanwhile. | No | `goingOnPausesMs` |
| All such pauses of one command | 10 s | Then the delivery is handed back. | No | `goingOnPausedMs` |
| A Message whose Signals are still under way | 5 s | The send answers after five to ten seconds. | No | `signalLookEveryMs` |
| A release of instances asking the engine | 15 s | Instances that did not answer are not released. | No | `answersWithinMs` |
| The Incidents page asking the engine about itself | 5 s | The page says it was not answered. | No | `operatorMs` |
| Lists of what fails again and again | 10 s | What is not answered by then is left out. | No | `listMs` |
| Histories for those lists | 5 s | As above. | No | `historiesMs` |
| An order or a reading of Timer starts waiting for a Worker | 10 s | An order that is not answered may still be taken. | No | `answerMs` |
| A look at the action history | 20 s | 503 and the log line `ActionHistoryTooLong`. | No | `lookLimitMs` |
| The command `create-population` | 1 min | It ends with an error. | No | `setupMs` |
| The migration connecting | 10 s | `migrationFailure`. | No | `migrationConnectionTimeoutMs` |
| One statement of the migration | 5 min | `migrationFailure`. | No | `migrationStatementTimeoutMs` |
| Drawing a diagram for a file without one | 1 s | No diagram: the page answers `noDiagram`. | No | `presentationGenerationDeadlineMs` (×2) |
| Connecting to Temporal | 5 s | The log line about the connection. | `PLATFORM_TEMPORAL_CONNECT_TIMEOUT_MS` | `defaultTemporalConnectTimeoutMs` |
| A Temporal that was away is tried again | 500 ms | The server and recovery Worker come back without a restart. | No | `reconnectMs` |
| A write in local mode waits for a locked file | 5 s | The request fails. | No | `defaultBusyTimeoutMs` (×13) |
| A database call of the server | connect 5 s, query 5 s, statement 5 s, lock 2 s, idle 30 s | The request fails. | No | — |

### A step or an instance stands still

| What waits or ends | How long | What you see | Can you set it? | Constant |
|---|---|---|---|---|
| One step of the engine on an instance | 30 s | If the Worker dies during it, the instance stands still up to that long. | No | `instanceTaskTimeout` |
| One step of the entrance | 30 s | If the Worker dies during it, everything at the entrance waits that long. | No | `ingressTaskTimeout` |
| Temporal's pauses between tries of the engine's own calls | 1 s, 2, 1 min | Doubling from 1 s to 1 min: a delay after an outage. | No | `retryPauses` |
| A step that no Worker takes | 5 min | It appears on the Incidents page. | No | `untakenAfterMs` |
| A step that is due and waits | 1 min | The instance and Incidents pages show it. | No | `waitingToldAfterMs` |
| A reading after the date of a step that waits | 1 min | The page learns of the delay. | No | `lookAfterMs` |
| Instances rebuilt after a restart: one that waited this long goes first | 2 min | Every instance gets a turn. | No | `longestWaitMs` |
| A deployment's program waiting for its check in one attempt | 40 s | It is tried again. | No | `deploymentWaitMs` |
| A Signal or called start that could not be handed over | 1 min, 5 min, 1 day | It arrives later; doubling up to 5 min, daily when the run's history is spent. | No | `offerPauseMs` |
| The standing entrance tries again | 1 min | After you removed the cause it goes on within a minute. | No | `standsMs` |
| A Timer start look that an operator failed | 1 min | It is looked at again. | No | `failedLookMs` |
| A Timer date that was called too early is asked again | 1 min | The date can fire up to a minute late. | No | `longestTooEarlyMs` |
| All waiting of thrown Signals for instances in line | 30 min | Later ones stop waiting. | No | `awaitedLimitMs` |
| A silent instance is named on the Incidents page | 2 min | Before the engine gives up waiting for it. | No | `silenceToldAfterMs` |
| Silences of one instance count together when this close | 3 min | Part of how the engine judges a silent instance. | No | `silenceGapMs` |
| A silent instance is remembered | 1 h | Commands that need it are refused quicker. | No | `silenceKeptMs` |
| The entrance is told as standing | 15 min | Answers say the engine stands still. | No | `standsAfterMs` |

### Scripts and service calls

| What waits or ends | How long | What you see | Can you set it? | Constant |
|---|---|---|---|---|
| Longest time the Script setting takes | 55 s | A higher value stops the Worker at its start. | No | `longestScriptMs` |
| One call of a service handler that says nothing else | 30 s | The handler is called again, without an end. It never becomes an incident. | Per handler | `handlerTimeoutMs` |
| A handler's sign of life | 20 s | A lost Worker is noticed after about a minute; the service may be called again. | No | `attemptBeatMs` |
| Longest time of one attempt of a service call | 1 day | Whatever a handler allows. | No | `longestAttemptMs` |
| A Script may still end when its Worker stops | 8 s | Else another Worker runs it again. | No | `stoppingScriptMs` |
| A process for Scripts beginning | 30 s | `readyz` fails when none can start. | No | `startMs` |
| The Worker's first check process answering | 20 s | The Worker does not start. | No | `readyMs` |
| Your stop signal before Compose kills | server 45 s, recovery Worker 40 s, engine Worker 10 s | Work under way counts as lost. | In `compose.yaml` | — |

### Timers and planned starts

| What waits or ends | How long | What you see | Can you set it? | Constant |
|---|---|---|---|---|
| A missed planned start is still taken | 1 min | Later than that it is reported missed. | No | `scheduleCatchupWindowMs` |
| A planned start that has not recorded a result is judged | 2 min | Then the page says what happened. | No | `scheduleTakeUpBoundMs` |
| A planned start's page calls it unanswered | 1 min | A hint on the page after its date. | No | `answeredWithinMs` |
| Temporal forgets a finished Schedule | 7 days | The ID can be used again; the log says `PlannedStartForgotten` if nothing tells what happened. | Temporal's | `scheduleForgottenAfterMs` |
| A timer's next date is shown as passed | 1 min | "Was due on …; the engine has not told what became of it". | No | `lateDateMs` |
| The instance page calls a step's date passed | 1 min | "A step whose date has passed may have run since this page was read", with when the engine was last asked. | No | `passedAfterMs` |
| What is shown of a timer is called old | 10 min | "The engine has told nothing newer of this timer since". | No | `oldReadingMs` |
| The page reads timers that are not confirmed | 20 s | The page refreshes by itself. | No | `readAgainMs` |

### How fresh pages and lists are

| What waits or ends | How long | What you see | Can you set it? | Constant |
|---|---|---|---|---|
| An open page asks again | 5 s, 30 s | Every 5 s while something is awaited or old, else every 30 s. | No | `readAgainAfterMs` |
| A page calls what it shows old | 1 min | The page says it is old. | No | `oldAfterMs` |
| Shortest pause between two looks at the running instances | 5 s | A smaller setting stops the recovery Worker. | `PLATFORM_PROJECTION_REFRESH_AFTER_MS` | `shortestLookPauseMs` |
| Every instance should be seen again within | 30 s | Else the log line `InstanceListSlow`. | No | `permittedAgeMs` |
| An instance with a step under way is read again | 20 s, 1 min, 12 ms, 5 s | 20 s to 1 min, by the number of such instances (12 ms each, counted every 5 s). | No | `activityPauseMs` |
| An instance that the list does not show yet is read again | 5 s | Doubling up to 5 min. | No | `firstPauseMs` |
| An instance whose answer was partly unusable is read again | 1 s | Doubling up to 5 min. | No | `firstIncompletePauseMs` |
| Longest pause between two readings of a stuck instance | 5 min | The page shows it as unreadable or old. | No | `longestPauseMs` |
| A step that the list lacks counts against all instances | 10 min | Lists say they are old. | No | `missedForAtMostMs` |
| A look that began this long ago is late | 30 s | Lists say they are old. | No | `lookLateAfterMs` |
| An engine that is silent this long was out | 30 s | Turns between instances. | No | `outageFromMs` |
| Pauses when Temporal has no room for a question | 1 s, 2 s, 4 s | The log line `InstanceListRefused`. | No | `refusalPausesMs` |
| Your looking at an instance asks for a new reading | 1 min | A fresher page. | No | `readingWishLastsMs` |
| Business keys of open instances are collected | 30 s | Keys appear in lists later. | No | `businessKeyRoundEveryMs` |
| Names of steps in a file that cannot be told | 10 min | After a repair the names come back within that. | No | `unknownHeldMs` |
| A version whose tasks cannot be compiled | 10 min | It is tried again after that. | No | `failureHeldMs` |
| The platform looks again that the engine is still its own | 10 min | `engineOther` if not. | No | `lookEveryMs` |
| Steps of an ended instance the engine does not know are given up | 1 h | They are marked missing. | No | `goneAfterMs` |
| Local mode: a list waits for the engine | 5 s | The list counts what did not answer. | No | `silenceLimitMs` |
| Local mode: a reading says how old it is from | 30 s | The list says its age. | No | `localReadingMaxAgeMs` |
| A Signal that failed is shown on an instance's page | 30 days | Then it no longer appears. | No | `signalShownMs` |

### Work that is tried again, and log lines

| What waits or ends | How long | What you see | Can you set it? | Constant |
|---|---|---|---|---|
| Longest pause before a failed item is tried again | 5 min | `versionPending` or `completionUnderway` for up to 5 min after an outage. | No | `longestBackoffMs` |
| Longest pause of a whole kind of work that could not be listed | 5 s | It goes on within that after an outage. | No | `longestFamilyPauseMs` |
| Longest pause of an item in some kinds of work | computed | Shorter for incident actions (1 min), a day for unread history days. | No | `longestItemPauseMs` |
| One summary line of the recovery Worker | 5 min | Counts of the work done. | No | `intervalMs` |
| The same failure is logged again | 5 min | The line says how often it came (`repeated`, `others`). | No | `quietMs` |
| The same line about one failing instance | 10 min | Fewer lines. | No | `toldAgainMs` |
| A sent Message or Signal without an answer is asked for | 30 s | Then less often; the send stays open on the page. | No | `openAskedAfterMs` |
| At least this often it stays asked | 1 h | As above. | No | `openAskedAtLeastEveryMs` |
| An answer counts as forgotten this much before Temporal forgets it | 1 h | "May have been delivered". | No | `forgottenSoonerMs` |
| The search for instances without a record | 10 min | Lists say instances are missing until it ran. | No | `instanceSearchEveryMs` |
| What the engine started by itself is looked for | 30 s | Such instances appear in the lists. | No | `shortInstanceSearchEveryMs` |
| The search counts as behind | 30 min | The page says so. | No | `behindMs` |
| The time up to which the search is certain lies back | 20 min | The page says from when it searched. | No | `certainAfterMs` |
| Once in this time the search looks further back | 1 day | An instance that is told is asked for again. | No | `dailyMs` |
| An unanswered question about a released instance is asked again | 1 h | The page says if a released instance runs again. It stays released. | No | `releasedAskedAgainMs` |
| Instances whose history was given up are asked for | 10 min | As above. | No | `givenUpAskedEveryMs` |
| A released instance is looked for | 30 days | Then no longer. | No | `releasedAskedForMs` |
| A released instance is asked for once in | 1 day | As above. | No | `releasedAskedEveryMs` |
| The check of the action history | 1 day | A damaged entry is logged again each day. | No | `checkEveryMs` |
| A file whose history days cannot be read is read again | 1 day | After a repair it is read within a day. | No | `unreadHistoryDaysRestMs` |

### Local mode

| What waits or ends | How long | What you see | Can you set it? | Constant |
|---|---|---|---|---|
| Rounds for what the engine has not taken | 10 s | Starts and versions are taken up later. | No | `engineRoundEveryMs` |
| Pause between rounds of starts by timers, and before names of steps are read again after a failure | 10 s | A delay in local mode. | No | `pauseMs` (×2) |
| A process whose timers could not be settled rests | 1 min | Twice as long after each further failure. | No | `restMs` |
| The longest such rest | 5 min | Until the next reading of the timer. | No | `longestRestMs` |
| The search after a failed step | 1 min | Lists say instances are missing meanwhile. | No | `retryMs` |

### Deletion and retention

Deletion cannot be turned on in this release. The rows about deleted instances, Messages and Signals say what holds once it can.

| What waits or ends | How long | What you see | Can you set it? | Constant |
|---|---|---|---|---|
| A setting that lets more be deleted waits | 1 day | Nothing: deletion cannot be turned on in this release. | No | `deletionWaitsMs` |
| The count of what would be deleted | 10 min | The age of the count. | No | `countEveryMs` |
| The page calls the count late | 30 min | It says the count is old. | No | `lateAfterMs` |
| "Due soon" in that count looks ahead | 30 days | The count's second figure. | No | `deletionSoonDays` |
| An instance that could not go is looked at again | 10 min | Nothing yet: nothing deletes. | No | `againAfterMs` |
| The data of a deleted instance stays after the decision | 1 h | Nobody sees the instance any more. Turning deletion off within the hour brings it back. | No | `clearedAfterMs` |
| The clearing may be late | 10 min | Beyond that no further instance is chosen for deletion until it has caught up. | No | `behindAtMostMs` |
| The ID of a deleted instance stays used | 400 days | 410 `instanceDeleted`. After that 404, and the same start ID begins a second instance. | No | `deletionNoteDays` |
| The same where Temporal keeps ended instances for more than 370 days: so much longer than Temporal | 30 days | As above. | Only through the Namespace's retention | `notedBeyondRetentionMs` |
| A sent Signal, or a sent Message that reached nobody, stays so much longer than Temporal keeps its answer, and never shorter than the default days of the deletion | 1 h | After that the same one under the same identifier is sent again. | The default days, in the section "Deletion of ended instances" | `forgottenAnswerLaterMs` |
| What the database refuses to remove is left out | 10 min | A line of the recovery Worker each time. Everything else goes. | No | `leftOutForMs` |
| Retention assumed where Temporal does not tell it | 1 day | What is counted as lost history. | No | `assumedRetentionMs` |
| Temporal keeps ended instances and their answers | 7 days in the quick start | After it, old instances cannot be read and a repeated start begins again. Use at least 30 days and twice the age of your oldest backup. | Yes: the Namespace's retention | — |

### Checking a model, Scripts, hangs and timers

| What waits or ends | How long | What you see | Can you set it? | Group constant |
|---|---|---|---|---|
| A first, quick check of a model | 2 s | Then it runs longer. | No | `admissionLimits.quickMs` |
| The longest check of a model | 10 s | `host.admission.noVerdict`. | No | `admissionLimits.runMs` |
| The same file gets the same answer | 10 min | It is not checked again before. | No | `admissionLimits.repeatMs` |
| An unused check process ends | 1 min | The next check starts one anew. | No | `admissionLimits.idleMs` |
| The engine waits for a silent instance | 10 min | `host.population.receiverUnanswered`. | No | `silenceLimit.ms` |
| The Worker's hang watch ticks | 1 s | Sixty ticks without an answer of the main thread end the process. | No | `hangLimits.tickMs` |
| Ticks that a main thread may miss | 60 | Then the process ends itself. | No | `hangLimits.ticks` |
| A Script gets no process | 10 s | The Script is tried again. | No | `scriptProcessLimits.giveUpMs` |
| An unused Script process ends | 1 min | Nothing. | No | `scriptProcessLimits.idleMs` |
| A Timer whose date has passed is read again | 30 s | Timers page. | No | `timerReadIntervals.afterDateMs` |
| A Timer without a date yet is read again | 5 s | Timers page. | No | `timerReadIntervals.withoutDateMs` |
| Every other Timer is read again | 5 min | Timers page. | No | `timerReadIntervals.otherwiseMs` |

## What is removed, and when

Nothing but what this table says is removed by the product.

| What | When | What stays | Read more |
|---|---|---|---|
| Ended instances in the platform's database | Never: nothing is deleted yet, and the database only grows. | Everything. | [Incidents: Deletion of ended instances](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#deletion-of-ended-instances) |
| Ended instances, their history and their answers in Temporal | After the Namespace's retention period. | What the platform had read stays; what it had not read is lost and marked. | [Backup guide: Before anything happens](BACKUP-AND-RESTORE-GUIDE.md#before-anything-happens) |
| Answers that a repeated start or command would get | With Temporal's retention; then the same identifier can begin again. | The platform's own stored answers. | [Server: A start whose outcome stays unknown](../platform/apps/server/README.md#a-start-whose-outcome-stays-unknown) |
| An instance's memory of the inputs it took | The oldest goes; the newest 64 surely stay, at most 1,024. | A later repeat is judged as a new input. | [Lifecycle: Repeated inputs](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#repeated-inputs) |
| The entrance's memory of commands and deliveries | Beyond the last 1,024. | A copy after that is judged as new, unless the platform still has the first answer. | [Lifecycle: Population command records](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#population-command-records) |
| A Temporal Schedule of a planned start | By Temporal, 7 days after its last event; a paused one stays. | The platform's entry, until you remove it. | [Scheduling: Exact Temporal Schedule policy](BPM-PLATFORM-DEFINITION-SCHEDULING-SPEC.md#exact-temporal-schedule-policy) |
| A planned start's entry in the platform | Never by itself; you remove it. | — | [Scheduling: HTTP surface](BPM-PLATFORM-DEFINITION-SCHEDULING-SPEC.md#http-surface) |
| Deployed versions and their files | Never; there is no undeploy. | Every version. Each deployment counts to 4,096 for good. | [Incidents: How many deployments an engine takes](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#how-many-deployments-an-engine-takes) |
| Sent Messages and Signals in the platform's list | Only one whose sending was withdrawn before an answer. | Every answered one. | [Messages: How a sent Message is kept](BPM-PLATFORM-MESSAGE-INGRESS-SPEC.md#how-a-sent-message-is-kept) |
| The action history (who did what), both copies | Never. | Everything. | [Backup guide: How much the database grows](BACKUP-AND-RESTORE-GUIDE.md#how-much-the-database-grows) |
| Open tasks and open incidents in the lists | When the platform learns that they ended. | The instance and its history. | [Incidents: How a page keeps up](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#how-a-page-keeps-up) |
| Log files in the shipped Compose setup | Docker keeps 5 files of 10 MB for each service. | The programs rotate nothing themselves. | [Server: Running the server](../platform/apps/server/README.md#running-the-server) |
| The recovery Worker's health file | At each start. | — | [Recovery Worker: When it hangs](../platform/apps/recovery-worker/README.md#when-it-hangs) |
| The files of local mode | Never by the product. | All five files. | [Backup guide: If a file of the local mode is damaged or missing](BACKUP-AND-RESTORE-GUIDE.md#if-a-file-of-the-local-mode-is-damaged-or-missing) |
| Backups | The product neither makes nor removes them. | — | [Backup guide: Taking a backup](BACKUP-AND-RESTORE-GUIDE.md#taking-a-backup) |
