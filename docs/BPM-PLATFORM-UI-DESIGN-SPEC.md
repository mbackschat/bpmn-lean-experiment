# BPM platform UI design specification

## Status

**Implemented, independently closure-reviewed, and maintained.** The M3 shell, shared UI kit, feature CSS Modules, responsive collection, complete declared-state fixtures, real-host showcases, and deterministic desktop browser evidence implement this visual and interaction contract. It changes no BPMN meaning, engine contract, or platform authorization rule and is classified non-material under the [independent cold-review negative case](kernel/ENGINEERING-POLICY.md#reviews).

## Independent cold-review receipt

| Stage | Review target | Isolation | Verdict | Correction audit |
|---|---|---|---|---|
| Proposal | `1f617ef` | `fork-turns-none` | `approve-with-required-edits` | `c3f6671` |
| Semantic checkpoint | `not-applicable` | `not-applicable` | `not-required` | `not-applicable` |
| Closure | `45c4bfc` | `fork-turns-none` | `approve-with-required-edits` | `afc4b63` |

The context-cold proposal reviewer completed two warm correction rounds and approved `c3f6671`. A separate context-cold closure reviewer required four bounded corrections at `45c4bfc`; two warm audits approved the final correction target `afc4b63`.

## Owner motivation and product vision

The owner expects M3 to establish the visual and interaction foundation for the BPM platform, not merely make the current showcase pass. The product should look deliberate and professional at first contact, remain efficient for sustained work, and be reviewable in a real browser at the primary 1280-pixel desktop width and a 1600-pixel wide viewport.

The initial M3 browser review found weak hierarchy, oversized nested cards, redundant headings, cramped forms and actions, and task rows that did not adapt to their content width. The owner selected CSS Modules, asked for common React Aria practices, prohibited horizontal task-row scrolling, and required browser-driven functional correction across representative desktop widths. CIB Seven and Camunda 8 may inform grouping and workflow, but the product must not copy their appearance or technology stack.

The project-specific result should improve on the references where possible: one coherent shell, full-content task work, container-responsive collections, honest retry and indeterminate states, accessible custom styling, and a diagram surface that explains both source-owned and generated presentation provenance.

## Design intent

The UI is a professional operational work surface: calm, dense enough for real work, clear under failure, and usable without learning internal architecture. Visual hierarchy comes from typography, spacing, alignment, borders, and state, not from repeated oversized cards, decorative gradients, or excessive all-caps labels.

The visual language is project-owned. The [pattern-first UI/UX and information-architecture research](research/BPM-PLATFORM-UI-UX-INFORMATION-ARCHITECTURE-RESEARCH.md) and [information architecture specification](BPM-PLATFORM-INFORMATION-ARCHITECTURE-SPEC.md) inform functional grouping, while React Aria supplies accessible behavior and state attributes. None of these sources dictates this product's appearance.

## Content-first presentation

Choose the reading task before the component. For each new or changed surface, state the question the user is trying to answer, the few facts needed to answer it, the next useful action, and which supporting information needs sustained reading. An API record is an input to this decision, never a screen design. Existing components and passing accessibility or overflow checks do not establish that a presentation is suitable.

| Content and user need | Presentation |
|---|---|
| Short, comparable facts for scanning several records | A compact summary table, with labelled cards when the container becomes narrow |
| Record-specific explanations, structured metadata or long values | A full-width reading area beneath the selected summary, or a dedicated detail view |
| Extended reading or multi-step work | A dedicated view with a clear return path |
| Machine payload needed for diagnosis | A secondary, explicitly labelled raw-record disclosure after the readable explanation |

Do not place paragraphs, nested records, forms or raw JSON in narrow table columns. A disclosure button does not make its content suitable for a cell. Preserve visible summary context and group supporting facts by meaning; do not promote every API field to an equally prominent column. Use real-length content and expanded states when judging the design. Wrapping content until it fits is not evidence that it is readable.

For Action history, the first question is “What happened, who did it, and what was the outcome?” Action, outcome, person, time and process navigation answer that question. Exact task, occurrence and recording identifiers are supporting details; raw event JSON is a further diagnostic level. This hierarchy must remain clear at both supported widths.

## Source-grounded design preflight

Before production code for a material Product 2 UI/UX surface, inspect the analogous CIB Seven behavior first when it exists, using current documentation and the pristine pinned source checkout recorded in [SOURCES.md](SOURCES.md). Inspect at least one other established solution when it fills a CIB Seven gap or supplies a useful independent comparison. The owning research and product contract record the observed reference behavior, what this project will adopt, where it will deliberately deviate, and what it will exclude, plus the public engine or platform fact and acceptance oracle that support each decision. If no comparable product surface exists, record that absence instead of inventing a precedent. Do not copy source code, styling, assets, private data models, or product terminology.

The preflight precedes red/green production work. Tests then lock the selected project behavior and at least one realistic reference-shaped alternative that would be wrong for this contract. Desktop geometry and interaction evidence remain the blocking closure oracle; an optional manually invoked screenshot may aid human review but does not replace the preflight or become a release gate.

### Business Process public delivery preflight

The [approved public-delivery proposal](PRACTICAL-CIB7-COVERAGE-TARGET.md) reuses the existing deployment modal and exact-version Start surface. Inspection of pristine CIB Seven `5a45b47` covered the [generic-variable form](../../oss/cibseven/cibseven/webapps/frontend/ui/tasklist/client/scripts/form/directives/cam-tasklist-form-generic-variables.html), its adjacent controller, and the [explicit Process Start modal](../../oss/cibseven/cibseven/webapps/frontend/ui/tasklist/client/scripts/process/plugins/action/modals/cam-tasklist-process-start-modal.html) and controller; those owners are unchanged from `v2.2.0`. Current [CIB task-form documentation](https://docs.cibseven.org/manual/latest/user-guide/task-forms/) includes generic Start forms with Add/Remove variable controls, while [Camunda's Process-start guide](https://docs.camunda.io/docs/components/tasklist/userguide/starting-processes/) independently separates selection, explicit Start and subsequent task navigation. Adopt labelled name/value rows and visible Add/Remove actions; deliberately fix their type to String because this increment selects only explicit string input. Exclude type selection, Load Variables, Object/File controls, field defaults and a raw JSON editor. Empty strings remain explicit values, and names use the public command's unique, well-formed Unicode and scalar-order contract.

The exact source-overlay triple has no analogous CIB UI surface. Its authority is the proposal's closed transport contract: an optional JSON file plus literal ID and lowercase SHA-256, supplied together or omitted together. The browser editor provides single-line ID entry; the public API retains its complete Unicode-ID contract. Send the ID as a UTF-8 `text/plain` file through native multipart transport without parsing the overlay, computing its identity or hand-setting a multipart boundary. Keep errors and entered values in the existing modal and disable controls during submission. Existing source-bound showcase and Alpha start commands remain exact; other definitions begin with zero input rows and require explicit user input. Focused client/form checks separate byte capture, partial triples, duplicate names, Unicode ordering and empty values; [focused production-browser controls](../showcase/platform-ui-quality/e2e/business-delivery-controls.spec.ts) additionally own keyboard affordance, desktop geometry and draft continuity; the real-host journeys own complete deploy/start/Work acceptance.

### Business key preflight

Pristine CIB Seven `5a45b47` puts a field "Business key" above the variables of its [generic start form](../../oss/cibseven/cibseven/webapps/frontend/ui/tasklist/client/scripts/form/directives/cam-tasklist-form-generic-variables.html), without a word on who sees the key, and shows it on the [page of the instance](../../oss/cibseven/cibseven/webapps/frontend/ui/cockpit/client/scripts/pages/process-instance.html). Adopt the field above the inputs, also where a showcase brings its own data, and in the form that starts a version by a Message. Deviate by saying beside it that everybody who sees a task of the instance, or of a process it calls, sees the key, and by showing the keys in the [list of tasks](BPM-PLATFORM-HUMAN-WORK-SPEC.md#business-keys), where people look for their work. A list never shows a key without the process it belongs to and the instance's identity, since keys repeat.

CIB's page of a process [offers the business key first](../../oss/cibseven/cibseven/webapps/frontend/ui/cockpit/plugins/base/app/views/processDefinition/process-instance-search-config.json) among the criteria for its instances, compared exactly, and shows it as a column. Adopt the exact comparison. Deviate by [searching all processes at once](BPM-PLATFORM-PROCESS-INSTANCE-SEARCH-SPEC.md#searching-by-a-business-key), by finding the started instance also by the key of one it calls, since there is no page of its own for that one, by showing the keys beneath the instance's identity instead of in a column that most rows would leave empty, and by giving field and keys to the operations group only.

### List search preflight

Pristine CIB Seven `5a45b47` puts a [search over its list of tasks](../../oss/cibseven/cibseven/webapps/frontend/ui/tasklist/client/scripts/tasklist/plugins/cam-tasklist-search-plugin-config.json) in which a person chooses criteria, operators and values, with the task name as the default. Adopt that the server searches and that the search stands in the page's address. Deviate with [one field for plain words](BPM-PLATFORM-HUMAN-WORK-SPEC.md#finding-a-task) that looks into everything a row shows, since a person who has a name or a number in hand should not have to know which criterion it belongs to. An empty answer names what may be missing. The incidents and held steps have the same field.

### Deployment notice preflight

Pristine CIB Seven `5a45b47` shows an author nothing about a model it accepts: it logs parse warnings on the server ([`BpmnParse`](../../oss/cibseven/cibseven/engine/src/main/java/org/cibseven/bpm/engine/impl/bpmn/parser/BpmnParse.java), `logWarnings`), its [successful deployment answer](../../oss/cibseven/cibseven/engine-rest/engine-rest/src/main/java/org/cibseven/bpm/engine/rest/dto/repository/DeploymentWithDefinitionsDto.java) holds the deployment and its definitions and no warning, and warnings reach a client only in the [report of a refused deployment](../../oss/cibseven/cibseven/engine-rest/engine-rest/src/main/java/org/cibseven/bpm/engine/rest/dto/ParseExceptionDto.java). No comparable surface exists to adopt. Product 2 lists each notice inside the success result of the deployment, as one sentence naming the element and saying what has no effect, under a visible count that also names the list for assistive technology. It uses the warning surface and no alert role, because the definition is deployed. A code the page does not know is shown with its identifiers. The notice is not stored and no later view repeats it.

### Decision file preflight

CIB Seven `5a45b47` gives a decision definition a [page of its own](../../oss/cibseven/cibseven/webapps/frontend/ui/cockpit/client/scripts/pages/decision-definition.html) with its key, version, version tag and deployment and a drawing of its table, and numbers its versions apart from the process; its cockpit has no way from a process definition to the decisions it calls. Product 2 deploys a decision only with a process, so the files stand on the page of the process version, below the diagram, and there is no separate collection. Each file shows its name as plain text, beside it a button that downloads the exact bytes, its decision IDs and its digest. The page fetches the file itself and has the browser save it only once it has arrived as it was deployed; otherwise it says why not. A sentence says that a changed table makes a new version and that running instances keep theirs. Since every process has its own copy, a decision ID that the newest version of another process has in a different file is named there with that process and version; it is a hint and no error. The table itself is not drawn, because that needs a renderer, which is a dependency of its own. A version without files shows nothing.

The deployment dialog takes all DMN files in one selection. A refusal can name a hundred places in them, so the result shows the first 20 findings and says how many more there are. Value lists that are not checked are a notice like the others.

### Calls between processes preflight

CIB Seven `5a45b47` gives a process definition a [table of the definitions it calls](../../oss/cibseven/cibseven/webapps/frontend/ui/cockpit/plugins/base/app/views/processDefinition/called-process-definition-table.html), with the calling activity and whether running instances call it or only the model names it. It has no table of the callers and nothing about newer versions, because a call there takes the newest version at the moment it begins. Here a version calls for good what was the newest when it was deployed, so the question is another one: which processes still use an older version, and what has to be deployed to change that.

The page of a version answers it below the notices, with the effect before any other fact: which version is deployed, which one the caller still calls, also for instances started tomorrow, and that existing instances and starts that name the caller's version keep it. The versions in use stand apart from older ones that a start can still name. Each entry leads to the caller's own version and shows every called version that deploying it again would change. Where one deployment is not enough, the present way of the calls stands beside what is available, with the files in the order to deploy them. Files that need each other in a round are told as that, with the process that needs a file of its own, since following a list of steps would never end. There is no button for all callers: each new version is a decision of its own, and what a caller reaches can differ after each step. An older version's page gives no such advice; in a file with several processes that is judged by the process that makes the call.

"Who is affected if I change this process?" is asked before a deployment, so all callers in use can be listed: the counts are of all, 50 are shown, and "Load more processes" shows the next ones, as for stopped instances. The further ones stay while the page reads the first ones again, and go where the order has changed.

Numbers are the engine's, with the number of the upload where that differs. The page of a called process says that its instances inside a caller are not listed there and are not reached from there. A version that calls nothing and is not called shows nothing, and one that waits for the engine says for what it waits or why the engine cannot take it, what ends that, and which other versions wait for it. The choice of the version marks it as "not in use yet". The calling activity is not named; the diagram on the same page shows it.

### Timer Start occurrence picker preflight

CIB Seven fires every Timer-start job automatically from deployment; its operator surfaces only list a job's due date and reschedule it, inspected in pristine CIB Seven `5a45b47` at the [process-instance Jobs tab](../../oss/cibseven/cibseven/webapps/frontend/ui/cockpit/plugins/base/app/views/processInstance/jobs-tab.html) and its [reschedule modal](../../oss/cibseven/cibseven/webapps/frontend/ui/cockpit/plugins/base/app/views/processInstance/jobs-reschedule-modal.html), whose radio choices separate computed recalculation from a free specific date. Beside the [timers that start by themselves](#timers-preflight), Product 2 plans one occurrence the engine computes, so the definition schedule panel adopts only the labelled choice: a fieldset named Occurrence lists the engine's due instants as native radio choices with their canonical UTC rendering, pages forward with Later occurrences and back with Next occurrences, and offers no free date or time input, since any other instant is refused. No component, styling, wording or library is taken from CIB Seven, and no frontend dependency is added.

### Untaken steps preflight

Pristine CIB Seven `5a45b47` lists the open external tasks of one process instance in a [tab of that instance](../../oss/cibseven/cibseven/webapps/frontend/ui/cockpit/plugins/external-tasks-process-instance-runtime-tab/process-instance-runtime-external-tasks.html), each with its topic, its Worker and the end of its lock; a task nobody took shows there only by its empty Worker, and its [query](../../oss/cibseven/cibseven/engine/src/main/java/org/cibseven/bpm/engine/externaltask/ExternalTaskQuery.java) can select the unlocked ones (`notLocked`). Nothing tells an operator across instances that a topic has no Worker, or from when a wait is remarkable. Product 2 adopts the handler as the thing to look for and deviates in two points: it tells the wait on the Incidents page over all instances, one line for each handler, and only from five minutes on. Since 2026-12-31 the table also has a line for a service that is called again and again without an answer, which CIB Seven shows as little: a lock that ran out only lets the next Worker fetch the task. Since 2027-01-01 it has one for a step whose Workers are lost at each call. It excludes a list of every open step, and it says that a Worker ended or hangs only there, where the server missed its sign of life. The [incident specification](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#steps-no-worker-has-taken) owns the contract and the [rendered section's tests](../platform/apps/web/test/untaken-steps.test.ts) lock its words.

### Failing steps preflight

CIB Seven has no such state to show: a command that fails is rolled back and its caller gets the error, and a job that fails becomes an incident. Product 2 follows the untaken steps on the Incidents page and deviates in one point: a line is one instance and not one handler, since the engine fails at the instance. The section stands above the held steps, because no operation helps, and offers none. The [incident specification](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#steps-the-engine-fails-to-carry-out) owns the contract and the [rendered section's tests](../platform/apps/web/test/failing-instances.test.ts) lock its words.

What stands of the engine itself has a section of its own above the table of incidents, since it concerns the whole environment and no instance names it. Where the engine could not be asked, one sentence says it for both sections. What the engine says of itself stands there in sentences and not in the table, since each cause needs its own instruction. Its lines are kinds of parts, each with what waits for it in the operator's words, and no Temporal ID: nobody can act on a single one. [Its tests](../platform/apps/web/test/standing-engine.test.ts) lock its words.

### Stopped instances preflight

CIB Seven has no such state to show: it stops no instance for want of room, and an instance ended by hand stands in its history as ended. Product 2 lists the stopped ones on the Incidents page behind the failing steps, the one noticed last first, with that time, what happened and why, and offers no operation, because none helps; the text says what an operator can do instead. The warning before the engine runs out of room for waiting instances stands above the incidents, since something can still be saved. A Signal that left somebody out has a section behind the stopped ones, and one whose receiver failed has the next. CIB Seven needs neither, because there the sender fails with its receivers and whoever acted is told. The [incident specification](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#an-instance-that-stopped-without-an-end) owns the contract and the [rendered sections' tests](../platform/apps/web/test/stopped-instances.test.ts) lock their words.

### Engine of the environment preflight

CIB Seven has no such state to show: its engine and its history share one database. Product 2 tells on the Incidents page which engine it works with. While Temporal shows that engine, or gives no answer, the section stands last and says it in plain sentences, with the time since when it is known. It names nothing of Temporal's own: the address and the first Run, which an operator compares by hand, stand in the log, and until a version is registered the section says in which line. An alarm may name the settings to check, never their values. Where Temporal shows something else, it stands first, above everything the wrong engine makes doubtful, and the page does not call itself empty. The [incident specification](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#the-engine-of-this-environment) owns the contract and the [rendered section's tests](../platform/apps/web/test/engine-population.test.ts) lock its words.

### Instances without a record preflight

CIB Seven has no such state to show, since an instance and its record are one row. Product 2 tells on the Incidents page which instances its engine has that it does not, by process and version and never by their identities. While something was found, could not be asked, or may still be found, the section stands above the incidents and the page does not call itself empty; otherwise it stands behind them and says until when everything was searched. Only instances that cannot be shown, because their version is missing or replaced, are an alarm. Those that are being taken up or were taken up are a status, with their numbers; the page says that the lists do not show those still to be taken up, and that the step statistics can come back later. The page of a taken-up instance says so above its tabs, and its row in the list says "Found in the engine". A missing version names the checksum of the file to deploy and the number it must become; a number that something else took asks for nothing, because nothing helps. The section offers no action. While an instance is not taken up, the inbox says in one line above its tasks that some may be missing, without a number, a link or an alarm. The [incident specification](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#instances-without-a-record) owns the contract and the [rendered section's tests](../platform/apps/web/test/instance-search.test.ts) lock its words.

### Incomplete histories preflight

CIB Seven has no such state to show: its engine writes the history in the transaction of the step, so nobody has to fetch it. Product 2 tells it on the Incidents page, where an operator looks first, as up to three numbers: the histories that may come to lack steps, with what to do and until when, the histories that are no longer read whole, and the ones that lack steps. It also tells there what the daily check of the action history found, only where something is damaged, missing, not comparable or not checked in time. The last two name their first 50 instances behind a disclosure. The first has no list, since a long outage would put every instance there, and stands above the incidents, since it has a deadline. No text claims that steps are lost before they are. The [incident specification](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#incomplete-histories) owns the contract and the [rendered section's tests](../platform/apps/web/test/history-losses.test.ts) lock its words.

### Deletion of ended instances preflight

The texts of CIB Seven's Cockpit name a view Cleanup: when the next clean-up runs, what the last ones removed, and for each definition its time to live and how many finished instances are cleanable. It can start a clean-up at once; whether one runs by itself stands in the configuration of the engine. Product 2 shows the setting and what it would do in one section of the Incidents page, last of all, since nothing there is urgent. It is never counted among the incidents, and the page calls itself empty beside it. The section says first whether deletion is on, then how many ended instances are past their days and how many will be within 30 days, and then those that stay although somebody may expect otherwise, each with its reason and what can be done. Each number says when it was counted, and an old one says what to check. Whatever lets more go than before asks first and says what is lost for good; whatever lets less go is done at once. Where a release cannot delete, there is no button, and a sentence says why. The [incident specification](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#deletion-of-ended-instances) owns the contract and the [rendered section's tests](../platform/apps/web/test/history-deletion.test.ts) lock its words.

### Unknown instances preflight

CIB Seven has no such state to show, since an instance and its engine cannot come apart there. Product 2 lists the instances Temporal does not know in a section of the Incidents page, with what may have happened to each, and offers one button that releases exactly the shown ones; the operator can leave single ones out. The dialog before it says what is lost and that it is final, and asks for a confirmation of its own where Temporal was put back. Where Temporal does not show the engine of this environment, the section only refers to the one about that engine. A release without an answer is offered again under the same ID and no other can begin before. The [incident specification](BPM-PLATFORM-INCIDENT-OPERATIONS-SPEC.md#instances-temporal-does-not-know) owns the contract and the [rendered section's tests](../platform/apps/web/test/unknown-instances.test.ts) lock its words.

### Timers preflight

CIB Seven's Cockpit shows timers in two places, inspected in pristine CIB Seven `5a45b47`. The [job definitions of a process definition](../../oss/cibseven/cibseven/webapps/frontend/ui/cockpit/plugins/jobDefinition/app/views/processDefinition/job-definition-table.html) stand with their state, activity, type and configuration and one button to suspend or activate, whose dialog asks whether existing jobs are included and whether the change happens now or at a date. The [jobs of one instance](../../oss/cibseven/cibseven/webapps/frontend/ui/cockpit/plugins/base/app/views/processInstance/jobs-tab.html) stand with their due date and remaining retries.

- Adopted: one state and one opposite action for each timer, a confirmation before it, and the model's schedule beside it.
- Different by contract: the page is one list over all processes under Operations, since somebody who holds timers asks which ones run. It tells who decided the state, separates a requested start from a started one, and counts the dates without an instance until somebody is done with them. A state that the engine has not confirmed is told as such.
- Excluded: a change at a later date, including existing instances, changing a due date, retries, filters, and a preview of the model's dates before the deployment.

The [scheduling specification](BPM-PLATFORM-DEFINITION-SCHEDULING-SPEC.md#timers-that-start-instances-by-themselves) owns the contract; [the rendered page's tests](../platform/apps/web/test/timer-starts-panel.test.ts) lock its words.

### Sign-in preflight

CIB Seven's web applications, inspected in pristine CIB Seven `5a45b47`, show the name of the person in their [header](../../oss/cibseven/cibseven/webapps/frontend/camunda-commons-ui/lib/widgets/header/cam-widget-header.html), with the way out in its menu. When a request needs a sign-in, they [go to their own sign-in page](../../oss/cibseven/cibseven/webapps/frontend/camunda-commons-ui/lib/auth/index.js) and afterwards back to the same address; a form of the Tasklist can [save what was entered](../../oss/cibseven/cibseven/webapps/frontend/ui/tasklist/client/scripts/form/directives/cam-tasklist-form-camunda.js) before that.

- Adopted: the name stands in view on every page, the way out beside it, and an ended sign-in costs nobody what they entered.
- Different by contract: the customer's gateway signs people in, so the page has no sign-in page of its own. It stays as it is and sends the person to a new tab. It is also made for one person: once somebody else signs in, it stops.
- Excluded: accounts, passwords, a profile page and a list of sessions.

[Who is signed in](#who-is-signed-in) owns the contract; the [tests of the page's person](../platform/apps/web/test/signed-in-person.test.ts) and of [the shell](../platform/apps/web/test/app-shell.test.ts) lock it.

### Claimed tasks preflight

In CIB Seven the holder of a task is no more than a name on it, inspected in pristine CIB Seven `5a45b47`. The engine's own [release](../../oss/cibseven/cibseven/engine/src/main/java/org/cibseven/bpm/engine/impl/cmd/ClaimTaskCmd.java) removes whoever holds the task without comparing, and by default everybody in the task's group may do so. The Tasklist and the Cockpit let a person with the right remove the holder or type another user's ID. Delegation exists in the engine, but the pages have no button for it. The engine knows no absence, no deputy and no claim that ends by itself.

- Adopted: who holds a task is shown to those who can help, and they take the claim away, by which the task is open to its group again.
- Different by contract: the list is one over all processes under Operations and is searched by the name of the holder, since an operator begins with a person who is away. What is freed is the claim that was shown, a completion on its way comes first, and the history names the operator and the former holder.
- Excluded: handing a task to a named person, because the platform has no directory and a mistyped name would lock the task again; delegation; deputies; and claims that end by themselves.

A task that the model gives to a person stands in their inbox and in this list from its beginning, as "Claimed by" them like any other. The dialog before freeing says both ways in which somebody can hold a task, and that the holder can claim it again only if they belong to those who then can. **Release** in the inbox asks in such a dialog where the holder would lose the task for good, and asks nothing where they can claim it again.

A task for which the model names no group stands in the inbox of the operations group, and in this list once claimed, with "The model names no group" in the group's place.

The [work specification](BPM-PLATFORM-HUMAN-WORK-SPEC.md#who-holds-a-task-and-how-an-operator-frees-it) owns the contract; [the page's tests](../platform/apps/web/test/claimed-tasks-panel.test.ts) lock its words.

### Messages preflight

CIB Seven sends a Message by its name over `/message`. Its open web application, inspected in pristine CIB Seven `834a987`, has no page for that, only the texts of two dialogs in its language files: one sends a Message to an instance, where the name is chosen or typed, and one sends a batch to the instances that were found.

- Adopted: an instance's page leads to the sending, and the name can be typed.
- Different by contract: the form is a tab **Messages and Signals** under Operations, since a Message can also begin a process, and below it stand the Messages sent last, with who sent each, when, its name, its business key and its result. **Send a Message** on an instance's page opens that form with this instance filled in. Nobody is chosen as the receiver beforehand: the person says whether the Message goes to an instance that waits, begins a process, or does either.
- Excluded: the batch, and a list of names to choose from. Values that are compared with the waiting step alone (`matchLocal`) and lists of texts are for programs.

Everybody who is signed in sends a Message that begins a process. Only the operations group reaches an instance that waits and sees the list, so the form offers everybody else no choice, says so and names who can. **Send a Message** is not shown to them. What was entered for an instance that waits never becomes the start of a process by itself, as where the person was taken out of the group meanwhile: the entries stay, **Send** refuses them with the reason, and **Let it begin a process instead** is a press of its own. While the platform has not said yet who may what, **Send** takes no press.

Each result says what happened and what the person can do next:

- One that did nothing is no alarm, and says what to compare or to change before the next press, which sends a new Message.
- One that is still open (`undecided`, `notTaken`, `operatorNeeded`) says that it is no failure. The page repeats the first two three times, five seconds apart, under the same identifier, and then leaves it to the person: the same entries sent again, or **Ask what became of it**, are still the same Message. An `undecided` one says that the platform does not send it again by itself and that whoever sent it has to, also in the list.
- After one that was delivered, that started a process or that may have been delivered all the same (`mayHaveBeenDelivered`, `instanceFull`, `instanceSilent`), **Send** takes the same entries no second time. The page knows the last 50 of them until it is reloaded. Other entries are another Message, and **Send the same once more…** allows the same again.

The [specification of the Messages](BPM-PLATFORM-MESSAGE-INGRESS-SPEC.md#messages-sent-by-their-names) owns the contract; the tests of [the page](../platform/apps/web/test/messages-panel.test.ts), of [the texts](../platform/apps/web/test/message-result-texts.test.ts) and of [the sending](../platform/apps/web/test/message-sending.test.ts) lock it.

### Signals preflight

CIB Seven sends a Signal by its name over `/signal`, and its open web application, inspected in the same revision, has no page for that. The form is the second part of **Messages and Signals**, behind the choice between a Message, which one receives, and a Signal, which everybody receives. Only the operations group sees the choice; everybody else reads who can send a Signal. Values, results that are open, repeated presses and the list work as for a Message, and a Signal without a final answer is told of beside the Messages too, where a reload leads.

- **A question stands before every Signal.** It names the Signal, says that it reaches every waiting instance of every version and begins every process whose newest version begins with it, that the operations group may send to all of them, and that nothing takes it back. The focus is on **Do not send**.
- **The question tells no number.** The platform cannot count those who wait for one name today, and a wrong "nobody" would be worse than none. It says so, and that above 1,000 nobody receives it. The answer then has the numbers.
- **It tells what the Signal holds up:** all other Messages and Signals, and every process that a Message or a Timer begins, with the time measured for 100 and for 1,000 receivers. It says too that starts by hand, tasks and running instances go on as usual.
- **It names who sent a Signal of the same name that has no answer yet,** as far as the list shows one, since only that person can send that one again and a new one reaches everybody beside it. Of a Signal that this tab sent it says that the same values are the same Signal again.
- **It says that a model under `bpmn-2.0.2` takes no Signal by its name,** before the press and where nobody received one, so that nobody takes such a model for reached.
- **A Signal that somebody did not take is no plain success.** The first 20 are named with the reason and the way to their page, and a press shows all others, below the form and in the list alike. Where the platform has no names for some, the page says how many and where to look. The text says that a further Signal reaches everybody anew. Where it ended before all were reached, the text says where to look for those left out, and that those who failed are to be corrected or ended before a new one is sent. No reason of one receiver is answered with the advice to send the Signal again. Where nobody received it, the text says that the Signal is over, and that this proves not that nobody waited.

The [specification of the Signals](BPM-PLATFORM-MESSAGE-INGRESS-SPEC.md#signals-sent-by-their-names) owns the contract; the tests of [the page](../platform/apps/web/test/signals-panel.test.ts) and of [the texts](../platform/apps/web/test/signal-result-texts.test.ts) lock it.

## Technology and ownership

React Aria Components owns accessible interaction behavior for controls. TanStack Query owns bounded HTTP state, and TanStack Table may own collection row modeling. `platform/ui-kit/` owns shared interaction components, one root-token and document-reset sheet, and co-located CSS Modules for every styled component. `platform/apps/web/` owns workspace composition and feature CSS Modules. A feature may place a shared component through its public `className`, but it may not restyle the component's internal structure or interaction state.

The implemented routing extension uses TanStack Router for typed hash locations and a shared application QueryClient for Work reads and the Process metrics definition/version selector. Definitions and Operations retain their bounded feature loaders; no wholesale data-fetch migration is selected. The [information architecture](BPM-PLATFORM-INFORMATION-ARCHITECTURE-SPEC.md#browser-location-and-state-ownership) owns URL selection, Back/Forward and mutation guards. React Activity retains visited workspace drafts within the browser session; controls and exact operations remain feature-owned. Its [composed acceptance](BPM-PLATFORM-INFORMATION-ARCHITECTURE-SPEC.md#acceptance) qualifies routing independently of the historical review receipt above.

Global CSS is limited to document defaults, font inheritance, root tokens, and the intentionally global `bpmn-js` viewer surface. Feature selectors, responsive rules, and business-state styling belong in CSS Modules. React Aria data attributes such as `data-hovered`, `data-focused`, `data-pressed`, `data-disabled`, and `data-pending` are selected only beneath the owning module root. No second global component sheet, feature-wide selector, or application override becomes an implicit theme layer.

## Visual foundations

The visual foundation is the following exact token contract. Token names are stable CSS custom properties; values change only through this owner rather than through local near-matches.

| Token | Exact value | Use |
|---|---:|---|
| `--ui-color-canvas` | `#f4f7f6` | Page and shell canvas |
| `--ui-color-surface` | `#ffffff` | Primary working surface |
| `--ui-color-inset` | `#f7faf9` | Rows, grouped fields, and other inset surfaces |
| `--ui-color-text` | `#17211f` | Primary text |
| `--ui-color-muted` | `#52645f` | Secondary text |
| `--ui-color-border` | `#c8d6d1` | Ordinary borders and dividers |
| `--ui-color-accent` | `#0f6b5c` | Primary action and selected state |
| `--ui-color-accent-hover` | `#0b584d` | Hovered or pressed primary action |
| `--ui-color-accent-soft` | `#e6f2ef` | Selected navigation and contextual accent surface |
| `--ui-color-focus` | `#1769aa` | Visible focus ring |
| `--ui-color-error` / `--ui-color-error-surface` | `#982b22` / `#fdecea` | Error text and surface |
| `--ui-color-warning` / `--ui-color-warning-surface` | `#775400` / `#fff5d6` | Warning or indeterminate text and surface |
| `--ui-color-success` / `--ui-color-success-surface` | `#176b45` / `#e8f5ed` | Success text and surface |
| `--ui-font-family` | `Inter, ui-sans-serif, system-ui, -apple-system, BlinkMacSystemFont, "Segoe UI", sans-serif` | Product text; system fallback is authoritative when Inter is unavailable |
| `--ui-font-page` | `700 1.75rem/1.2 var(--ui-font-family)` | One workspace title |
| `--ui-font-section` | `700 1.25rem/1.3 var(--ui-font-family)` | Collection or selected-object heading |
| `--ui-font-body` | `400 0.9375rem/1.5 var(--ui-font-family)` | Body text |
| `--ui-font-label` | `650 0.8125rem/1.3 var(--ui-font-family)` | Control and responsive-cell labels |
| `--ui-space-1` through `--ui-space-7` | `4px`, `8px`, `12px`, `16px`, `24px`, `32px`, `48px` | Closed spacing scale |
| `--ui-radius-control` / `--ui-radius-surface` / `--ui-radius-pill` | `6px` / `10px` / `999px` | Controls, working surfaces, short badges |
| `--ui-border` | `1px solid var(--ui-color-border)` | Ordinary boundary |
| `--ui-shadow-surface` | `0 8px 24px rgb(23 33 31 / 8%)` | At most one primary floating or working surface |
| `--ui-focus-ring` | `0 0 0 3px rgb(23 105 170 / 32%)` | Focus-visible affordance with a solid `2px` focus outline |

The surface hierarchy is closed. The canvas has no border or shadow. One primary working surface may use `--ui-color-surface`, `--ui-border`, `--ui-radius-surface`, and `--ui-shadow-surface`. An inset or row uses `--ui-color-inset` plus a border or divider and never repeats the shadow. Controls use the surface color, control radius, and border. Status surfaces pair their semantic text and background tokens with an icon or explicit status word, so color is never the only discriminator. Decorative gradients are excluded from operational workspaces.

One page heading identifies the workspace; one section heading identifies the collection or selected object. Eyebrows are reserved for a material object class or status and are not repeated as decoration. Long Process, task, source, actor, and group identities use `overflow-wrap: anywhere` while action labels remain whole. Closely related labels and values use spaces 1 through 4; separate functional groups use spaces 5 through 7. Empty height is not added merely to make a panel look substantial.

## Components and patterns

Primary actions use a filled accent button. Secondary navigation and low-risk contextual actions use plain or outlined controls. Destructive actions require a distinct semantic treatment when introduced; release is not destructive and remains an ordinary task action.

Buttons use their natural content width in every layout, including responsive table cards, grids and vertical flex containers. The owner prohibits stretched full-width buttons: do not introduce `width: 100%`, flex growth, full-row flex basis or cross-axis stretching for buttons. The shared Button owns intrinsic sizing and start alignment; feature layouts wrap or stack compact actions without widening them. Navigation links may occupy their navigation rail, but action buttons do not. Preserve a minimum 44-pixel action height. Check narrow containers inside desktop viewports, including empty states and structured-form actions. Group explanatory text and its next action with a layout gap of at least `--ui-space-4` (16px), rather than relying on incidental paragraph margins.

The upper-left brand links to the initial Work inbox, with a visible hover and keyboard focus state and an accessible home label. It uses the same router and pending-action safeguards as other navigation.

**Explicit controls throughout the product:** use visibly styled, verb-labelled buttons for actions, links for navigation, and plain text for names and descriptions. A title, row, card or colored area is not an action control. Never make an essential action depend on clicking an unmarked surface or discovering hover behavior. A button role alone does not establish a visual affordance: action controls need persistent button styling and a visible focus state. Keep the object name separate from the verb; Edit task opens work, while Approve or Complete submits a decision. Standard tabs, disclosures and form controls retain their native interaction patterns. Apply this rule to new and changed surfaces, and verify the visible label, styling and keyboard behavior in their journey tests.

**Label values in every layout:** when a table becomes cards, retain a visible label for every value through the shared DataTable responsive pattern. Lead with the human-readable process name when an exact catalog match is available. Keep instance identity and definition version labelled; put file fingerprints and execution profiles in an inline Technical details disclosure with labelled fields. Never turn a row into an unexplained stack of identifiers by hiding its headers.

Design complete journeys before arranging controls: identify the user's objective, current object, primary action, visible outcome and next action using the [evaluation journeys](BPM-PLATFORM-INFORMATION-ARCHITECTURE-SPEC.md#evaluation-journeys). Inspection tabs cannot be the sole discovery path for a primary action. Definitions places its start form above the diagram on one page, with no tab bar or repeated Start shortcut banner; preparation focuses that exact version's starting details. Triggers is one collapsed section below the diagram, preserving its forms when hidden. Process metrics belongs in Operations with a contextual Definitions link, because navigation follows the user's operational question rather than the aggregate's data owner. After creation, What happens next leads human-work users to the task inbox; guided demonstrations automatically open the exact confirmed instance, show its published progress or terminal result, and offer View execution history. Definitions and instance details link back to the exact source/profile-matched Process description. Task names remain text, with a filled Edit task button and secondary Release control in the row's Action group. Opening a form must never look like submitting its business decision.

User-facing evaluation defaults to processes a person can perform. Prepare and foreground only examples with an evidenced Work journey; their human tasks must wait for the user. Automated test participants belong to an explicit isolated host, not a UI mode switch or the normal prepared catalog. Describe automation as a test script acting on a normal BPMN model, never as a different execution meaning of that model. The [RC walkthrough](BPM-PLATFORM-BROWSER-WALKTHROUGH.md#rc-process-showcase-catalog) owns launch details and the exact prepared selection.

Tabs organize related views of one selected object. They must use the React Aria Tabs pattern once the shared component is introduced. Until that extraction, native roles, selected state, focus behavior, and keyboard behavior must remain equivalent. Tabs do not switch between unrelated products.

Task collections use one native table, row, header-cell, and data-cell DOM at every width. Each data cell carries one visible responsive label in card mode; desktop headers are visually hidden only after those labels become visible. A collection-container query reflows the same row into a labeled card before controls or content need horizontal overflow. Table and card presentations never duplicate task content or actions, and the task collection never uses `overflow-x: auto`, an inner horizontal scrollbar, clipped cells, or a second viewport-specific DOM.

Forms give each field a visible label, an explicit semantic type, compatible current value, validation state, and nearby completion action. Boolean is an explicit true-or-false choice rather than an unchecked checkbox whose absence could be confused with false. An incompatible value displays a blocking explanation and no editable control.

The [failed-Process inspection contract](BPM-PLATFORM-FAILED-PROCESS-SPEC.md#source-grounded-product-decision) shows exact Compensation failure facts in Operations Overview, including all complete occurrence identities and the null/empty message distinction. It adds no recovery action or Compensation start form; History, export, Operator history, and honest Diagram availability retain their independent boundaries.

Use **Action history** instead of **Platform action record**, with the explanation **Who performed which actions, and their recorded outcomes.** Keep recorded task and operator actions separate from engine execution History and from claims about whether an incident is still current. Operations Action history foregrounds readable action, outcome, person and recorded time, with a visibly styled View process link for each hosting instance. Exact event and occurrence fields belong in the full-width details area beneath the summary, with labelled facts before a secondary raw-record disclosure. Explain self-only task visibility, that each list begins with what was recorded last, that the two lists are no single timeline, and partial source unavailability; an unsuccessful read must never look like an empty history. Keep task and incident paging independent under shared activity-type and process-instance filters.

A user-visible mutation is actionable only when its current public prerequisite is true. An unclaimed Work task remains visible with its explicit Claim action but exposes no completion entry point or editable completion form. Navigation does not silently claim a task. When a server returns a valid definite refusal, the UI reports the refusal and refreshes current state; exact-operation retry language is reserved for transport, malformed-response, or explicit indeterminate outcomes where delivery or commitment is genuinely uncertain.

Diagrams receive a stable minimum working height and use the full content width. Loading, generated-layout provenance, rendering failure, and missing presentation are visible states. Viewer attribution stays visible and unmodified.

The About capability overview groups entries by the canonical Family value, using one native table per expanded family at desktop widths, with one row per exact executable BPMN element variant. Status is always written as text; CIB evidence is never encoded only by color. Long restrictions wrap inside their cells, and the table reflows through its owning CSS Module without horizontal page overflow. A short summary precedes the table, but summary counts never become a combined BPMN/CIB/platform percentage.

When responsive tables become block layouts, their captions also become full-width blocks rather than retaining shrinkwrapped table-caption boxes. Desktop tables retain native caption layout. At the supported widths the About capability caption spans at least 90% of its table and fits within two text lines. **Implementation checkpoints**, **Executable BPMN elements and variants**, **Refused BPMN forms**, **Hosted engine restrictions** and **Outside the Practical CIB7 target** are independently collapsible sections. The first groups all seven historical checkpoint cards; the second contains the current capability families, each initially collapsed with its entry count and an independent Show/Hide control. Expand all families and Collapse all families operate only on those family groups, preserving the outer section and historical checkpoints. Refused BPMN forms groups the kernel's restriction rows the same way by semantic area, with its own Expand all areas and Collapse all areas; Hosted engine restrictions is one table. Both lead each row with the stable refusal or host code as a row header, wrapped within its cell. Outside the Practical CIB7 target is one table led by the element or variant each feature belongs to, and that variant's overview row states the feature in a muted note below its status text rather than in its restriction. Cards retain their titles, evidence, product surface and remaining limits without individual Show/Hide controls. Collapse meaningful groups rather than replacing each card with an extra interaction. Operational headings use **Process instances** and **Process diagram**; technical identity is explicitly labelled **BPMN process ID**. The catalog's **Show additional models** checkbox changes visibility only, and its entry button is spaced apart from definition controls.

## Disclosures and dialogs

Choose the interaction by the user's task, not by the available screen space:

| Need | Pattern | Required behavior |
|---|---|---|
| Optional explanation, source, start data or exact History values | Shared `InlineDisclosure` | An outlined Show/Hide button, expansion state announced through `aria-expanded`, content in normal document flow, and keyboard activation without moving focus away from the trigger |
| A bounded form or decision that temporarily needs attention | Shared `ModalDialog` | A descriptive title, centered bounded surface, dimmed backdrop, inactive background, contained keyboard focus and visible Cancel/Close action |
| A long or multi-step activity | Dedicated workspace/detail view | Stable navigation, sufficient content area and an explicit return path; do not squeeze it into an overlay |

Inline disclosures push following content down. They never float over unrelated controls, hide essential actions or require outside-click dismissal. The same visible button both expands and collapses the content; its label changes from Show to Hide. Toggling preserves the reading position and focus on that button, including when expansion updates a deep-link URL; disable the router's page-top scroll reset for these in-page updates. Browser acceptance checks both expansion and collapse after scrolling to the control, allowing only the browser's necessary scroll clamping when the document shrinks. Expanded code and identifiers wrap within the panel. Supplementary content may be collapsed initially; errors, prerequisites and the next primary action must remain visible without expansion.

Record details use the shared DataTable `rowDetails` pattern: the button belongs in the summary, while the content occupies a separate row spanning the collection width. Responsive cards keep that reading area below all summary fields. Keep summary values top-aligned and labels adjacent to their values; expanding details must not stretch the summary. Show labelled facts before an optional raw record. Collapsing removes the reading area and returns the original compact geometry while keeping focus on the trigger.

For large inventories, collapse meaningful groups rather than individual entries. Keep the group name and item count visible; provide Expand all and Collapse all when users need both a compact overview and full comparison. The controls retain keyboard focus, and collapsed descendants leave no empty decorative boxes. Inventory expansion is feature-owned local state, not URL or server state. The Definitions Triggers section is an explicit deep-link target and retains its existing `tab=triggers` URL representation.

Collapsed disclosures leave only their trigger visible: no empty border, background, padding or reserved content height. Keep decorative spacing and borders on an inner content wrapper, not on the React Aria `DisclosurePanel` that owns hiding. Browser acceptance compares the collapsed disclosure's height with its trigger before opening and after closing, as well as checking hidden content and keyboard behavior.

Modals open with focus on the first useful field or safe decision. Cancel/Close, Escape and backdrop dismissal restore focus to the opener. During an in-flight command, dismissal may be disabled only with an adjacent explanation; closing must never imply that a submitted operation was cancelled. Keep errors and entered values in the dialog after failure, and close after confirmed successful completion. Prevent duplicate submission. Use the shared React Aria components rather than imitating a modal with absolute positioning, elevated z-index or a styled disclosure summary.

The 2026-09-27 application audit covers all five former disclosure sites. Add BPMN definition uses a modal; showcase explanation, exact source/profile, showcase start data and exact History stimulus values use inline Show/Hide controls. The cancellation of a Process, from an incident or from the page of its instance, asks with one dialog that shares the modal foundation and retains its safe initial focus. Browser acceptance must distinguish these patterns: test backdrop/dismissal/focus for a modal, normal-flow expansion and collapse for inline information, plus errors, pending commands and both supported viewport widths.

## What a person may not do

The page offers deploying a model, preparing a showcase, planning or cancelling a start and sending a Message to a waiting instance only to the operations group. Everybody else reads in the same place who can do it, whom to ask, and what they can do themselves, so nobody fills in a form to be refused at its end. Until the page knows the person's groups it offers neither and says that it is checking.

The groups can change while a page is open. The page asks again when the person comes back to its tab, at once when they open the deployment dialog, and after each refusal. Whoever is no longer in the group then keeps an open dialog with everything chosen, a sentence says why it cannot be sent, and it can be sent once they are in the group again. The form of a planned start gives way to that sentence and comes back with the date that was chosen, and the one for a Message with its value. Why a request was refused stays there until the next one, and so does what the page says of a Message whose outcome it does not know. A refused repeat of a deployment whose first answer was lost also says to look for the version under Definitions, since the refusal tells only of the repeat.

What only the operations group may read goes from an open page as soon as the platform refuses it, with its names, buttons and search and with an open question about one of its entries, and the reason stands in its place. Any other failure leaves the last answer there and says how old it is.

The pinned Cockpit of CIB Seven shows deployments and has no form for a new one. Its Tasklist [lists only the processes that the person may start](../../oss/cibseven/cibseven/webapps/frontend/ui/tasklist/client/scripts/process/plugins/action/modals/cam-tasklist-process-start-modal.js) and says nothing of the others. Product 2 deviates by saying what is missing and who has it.

## Who is signed in

The side of every page says as whom the platform takes whoever uses it, as `GET /api/v1/me` answers: "Everyone who opens this page acts as demo-user." where nobody signs in, else "Signed in as Anna", with **Sign out** where the installation names an address for it. The page asks when it opens and whenever the person comes back to its tab, and until the first answer it names nobody.

A page belongs to the one person whom its first answer names. With every change it says for whom it was opened, and the server refuses the change for anybody else. What can go wrong stands in one line above the page, which stays in view, while the page itself and everything entered stay as they are:

- **The sign-in has ended.** The gateway answered 401 or led to its sign-in page; the page follows no redirect. The line offers a new tab to sign in. After that, a return to the first tab or the next answer takes the line away, and the same entries can be sent again.
- **Another person is signed in.** The page shows nothing that was answered for that person and sends nothing any more. The line names both and asks to copy what is needed and then to reload. If the first person signs in again in another tab, a return to this one takes it on without a reload.
- **The gateway does not name the person.** The line has the server's words and offers a new tab to sign in as well. Mostly the gateway's settings are wrong, and whoever runs the platform mends them, but one that lets visitors through names nobody where nobody is signed in.

Once the line goes, a screen reader is told that the person is signed in again. In a narrow window the line takes at most two fifths of the height and can be scrolled, so that it stays in sight and leaves room for the page.

A part of the page that is first opened after the sign-in ended says so in its place, and **Try again** loads it once the person is signed in; with another person signed in it asks for the page's own person or a reload. Whoever presses it stays at the place of the part. The same button stands where the connection failed. After an update of the platform only a reload helps, as the line says too.

After **Sign out**, "Back" can bring the page up from the browser's memory. Where people sign in, such a page hides itself as soon as it is left and is loaded anew when it is shown again, which leads to the sign-in.

Of a change that the platform did not take for one of these reasons the page says that it did nothing, and the same entries stay ready. Only where an earlier sending of it had no answer does it stay open what became of that one. A change that was answered in any other way is never told as one that did nothing.

## Entries that were not sent

Whatever was typed or chosen in a field and not sent is lost when the page goes. So before **Sign out**, a reload or the end of the tab the browser asks, in its own words, as it does while the outcome of an action is open. It asks as long as a field holds something else than it held when the person came to it. Fields that choose one value between them, as yes and no, count as one. It does not ask where nothing was entered, or where the entry was taken back or sent. As far as known, Safari on iPhone and iPad never asks before a page goes, so there such entries are lost without a question. **Sign out** stays in the same tab, since a new one would leave the person's page open.

One owner, `typed-entries.ts`, hears the entries of the whole page from the fields of the browser themselves, so a new form is covered without doing anything. Two things are said by hand. Fields that only choose what the page shows, as searches, filters and the choice of a version, are marked `data-only-shows`; a [test](../platform/apps/web/test/typed-entries.test.ts) names every one and fails at a new one, and at a control of the library that no field of the browser stands behind. A form that stays on the page after it was sent says so, or the browser would ask for nothing.

Going from one part of the page to another asks nothing, since the page keeps what was entered there. What takes a half-filled form away inside the page asks first, in the same browser dialog and once: **Back to tasks**, another task, another process or version, the link **BPMN Lean** at the top of the side, the browser's "Back" and "Forward", and an address typed in the same tab. Whoever stays finds everything as it was, the address too. One place decides, [`leaving.ts`](../platform/apps/web/src/leaving.ts), by comparing the address that comes with the task or the version that the form names as its own.

The page's own moves, which replace the address, ask nothing. Neither does a part of the page that moves on while the person is at another one, as when a task is completed only then, and the way back to it does not ask about its entries either. After a completed task nothing is lost. Two things still take entries without a question: a definition that was just deployed or prepared from a showcase shows its version in place of the one before, with an empty start form; and **Cancel** in a dialog drops what was entered in the dialog. A task that its person no longer holds [keeps its form](BPM-PLATFORM-HUMAN-WORK-SPEC.md#who-holds-a-task-and-how-an-operator-frees-it) and what was entered there.

## Requests without an answer and second presses

A start by hand, a start by Message, a Message to the waiting instances of a version and a [Message](#messages-preflight) or [Signal](#signals-preflight) sent by its name go under an identity that the caller owns, so that the same one sent again does nothing twice. The web page keeps the identity of each that it has no final answer for, the last 50 of each kind, in the tab's `sessionStorage`, apart for each person where people sign in, with its time, its process and version, which one sent by its name has not, and a SHA-256 digest of its values. The same values sent again, also after a reload or after another version was shown, go under that identity. An ID that the person wrote or asked for goes as it stands, and leaves an open request of the same values where it is. What the page itself refuses to send is not remembered. An answer that says what became of a request, or that nothing was done under its first sending while no other sending of it is on its way or went unanswered, takes it away, unless the panel that sent it is gone by then, as after another version or process was chosen: then nobody saw the answer, and the request stays. `localStorage` is not used: somebody else at the same computer who starts the same values means an instance of their own and must not be answered with an old one.

What is stored is not secret from whoever can read the storage. The digest of a short value, such as a business key of four digits, can be found by trying, and an ID that the person typed is stored as typed. Both stay in the storage of this tab until it closes, also after somebody else has signed in there, whom the page does not show them, and a browser that brings a closed tab back may bring them with it. Nobody but the pages of the platform's own address in that tab, and somebody at this computer's browser, can read them.

The panel that sends them says which requests the page has no final answer for and when each was sent, and that other values are a new request. Of one that a 409 `conflict` answered after an earlier sending it says instead that its ID, which it names, is used up, and that sending it again brings the same answer. Under that ID there may be somebody else's request or the person's own, which the engine refused, no longer keeps, or took under another name; the ID is what operations look it up by. It offers to forget each, so that a further sending is a new one, and takes a forgotten ID out of the form. The focus goes to the notice, or to the first field of the form once no request is left. Of a Message or a Signal sent by its name it can also be asked what became of it, which needs none of its values.

Not covered are a second tab, a closed tab, another browser or computer, and a browser that lets a page store nothing, where the identities last as long as the page, as the panel then says. A Message to waiting instances is asked after only as long as the engine keeps its answer to the command, and a start only as long as [the platform can still find it](BPM-PLATFORM-HUMAN-WORK-SPEC.md).

A button that acts at once takes every click, whatever moved before it, except the second of a quick pair, on whichever button it lands, since the first can have moved another button under it. A mouse goes by the browser's count alone: a click that it counts as the second or a later one of a series (`event.detail` above 1) follows the person's own double-click setting. A key has no count and two taps of a finger or a pen may be counted singly, so for these it is also a press within half a second of the last one on the same button, or a tap within half a second and 24 CSS pixels of the last one. A press that a held key repeats is not taken. Nothing is told of a press that is not taken. The shared button of the UI kit holds every press to this rule by itself. A button may say `everyPress`, and then takes each press, only where a second one does nothing, or nothing that matters, after the first: it reads, leads elsewhere, shows or hides, sends the same request again, or something else keeps it from acting twice, as **Create schedule** and **Deploy definition**. One that turns round or discards what will be sent, or whose place another choice takes, may not. Among those that say nothing of it are therefore all that do what cannot be taken back, **Leave out** and **Take in**, **Remove input**, **Forget it**, the choices beside a changed field or a stored value that does not fit, the confirmation of every question, and the buttons that put one of these where they stood. The last press is the last one on one of the buttons that hold the rule, or the last tap of a finger or a pen anywhere on the page. A held key counts as released where the window loses the focus or the page is put out of sight. The type of the button refuses `everyPress` to a button in the colour of danger, an `onPress` to a held button that sends a form, and every other handler of a press. A test fails where a page draws a button of its own or makes another element pressable, so that a new button holds the rule unless it says otherwise; an element that only watches the presses of what is in it says `data-watches-presses`.

So ten equal instances take ten clicks, with a pause after each, and **Start** takes no press while a start is under way. Not covered: a second press that the browser counts singly and that the limits above let through, which acts a second time; a key on a button that submits a form, which the browser sends before the rule sees the press, though no press moves the focus onto one; and a single click right after a list moved by itself, as when it was read again, which acts on what is there then.

**Create schedule** takes no further press after it has planned a date until another date is chosen or a schedule of that version is cancelled, since a further press could only be refused. The button keeps the keyboard focus and is marked `aria-disabled`, and the reason is announced. The form of the [Messages](#messages-preflight) does the same after a Message that did something. A publication form is gone once its publication is accepted, and a dialog that deployed closes.

## Responsive behavior

Responsive behavior is content-driven. The shell uses viewport breakpoints because it owns the viewport. A table, toolbar, form, or diagram uses a container query when its available width depends on surrounding composition.

At 1600 px the UI should support efficient scanning without stretching text across the entire screen. At 1280 px, navigation remains usable while collections reflow before controls wrap awkwardly. Narrower viewports may benefit from the same content-driven CSS, but they are not an MVP acceptance target and add no dedicated browser-test obligation.

Responsive adaptation prefers this order:

1. allow text to wrap at semantic boundaries;
2. reduce nonessential whitespace;
3. reflow columns into labeled groups;
4. stack related controls;
5. only then collapse a secondary control into a disclosure.

Clipping, character-by-character wrapping, hidden actions, and horizontal page or task-row scrolling are defects.

## Interaction and accessibility

Every interactive control has an accessible name and visible focus indication. Hover is an enhancement, never the sole disclosure of an action. Pending controls remain announced and prevent duplicate mutation. Disabled state must be distinguishable without relying only on opacity.

Error, warning, indeterminate, empty, and success states use semantic text plus role or live-region behavior appropriate to their urgency. The task detail remains open through transport failure, indeterminate completion, and semantic rejection so the user can understand or retry the same operation.

Native semantics are preferred. A visual card remains a table row where comparison is the primary task; a navigation control remains navigation; and tabs are not simulated by unrelated buttons without the complete tab contract.

Selecting a task transfers focus to the selected task heading after detail content is ready. Back returns focus to the exact task-selection control when it still exists, otherwise to the collection heading. A committed completion returns focus to the refreshed collection heading. Rejected, transport-failed, and indeterminate completion keep focus in the detail and move it to the explicit status or retry control without losing the retained operation. Definition selection keeps focus on the selector. Arrow-key tab changes keep focus on the selected tab and associate it with the visible panel. A diagram import failure moves no focus automatically but exposes an alert adjacent to the diagram heading.

Under `prefers-reduced-motion: reduce`, nonessential transitions, smooth scrolling, loading animation, and diagram viewport animation are disabled. State changes remain immediate and perceivable through text and focus. Loading, error, empty, pending, indeterminate, incompatible-value, source-DI diagram, generated-DI diagram, unavailable diagram, and rendering-failure fixtures are deterministic acceptance inputs rather than manually improvised states.

## Visual review protocol

The authoritative automated UI-quality lane belongs to Product 2 and is separate from `verify.sh`, Lean, semantic-core, BPMN-source semantic admission, CIB, differential, Temporal refinement, platform-backend, and showcase-compatibility loops. It is path-filtered to `platform/ui-kit/`, `platform/apps/web/`, their public UI-facing contracts, the fixed-fixture browser showcase, and its own workflow/configuration. Real-host browser showcases have their own type-compatibility and release-acceptance lanes. The UI lane also runs explicitly for M3 release acceptance and by manual dispatch. A semantic-only change does not install Chromium, build the web application, start the M3 host, or execute a screenshot comparison.

The UI-quality lane serves a production-built web bundle with Vite preview and fixed closed API-boundary fixtures independent of Temporal. Two pinned Chromium projects use `1280x900` and `1600x900` viewports. Both assert `scrollWidth <= clientWidth` for the document, workspace content, task collection wrapper, every row or card, selected form, and diagram surface; every primary action's bounding box remains inside its owning surface. Fixtures include multiple task states and deliberately long task, Process, actor, group, and occurrence identities. Role/name, Tab and arrow-key behavior, focus transfer and fallback, retained completion context, and actual computed reduced-motion behavior are executable assertions. The same functional command is required locally before push and in GitHub Actions.

Fixed fixtures must include the false side of every user-visible mutation precondition and at least one definite stale-precondition refusal. The About fixture additionally proves build-version visibility, the complete capability row set, explicit restriction and CIB-relation text, keyboard focus transfer, and no overflow at both desktop widths. Release acceptance additionally runs production-backed headless-Chromium user journeys from model selection or deployment through start, ordered interaction, terminal or resumption status, and applicable public history or audit. The journey complements the fixtures: fixtures separate failure classes deterministically, while the real journey proves that the product users are offered actually composes through its public boundaries.

One optional `toHaveScreenshot` assertion covers the wide Process-execution Diagram as a manual human-review aid. It runs only when explicitly requested in the digest-pinned Linux Playwright environment, waits for fonts and completed diagram rendering, disables animation and carets, and has no blocking CI or release role. Ordinary local and GitHub functional commands do not compare pixels or update the retained image. Manual regeneration uploads one candidate without changing the repository, and a human reviews it before any baseline commit.

Review expanded content, not only the collapsed overview. Record-detail browser checks require the reading area to span at least 90% of its collection, sit below the summary without increasing its height, and disappear on keyboard collapse with focus retained. Cover task actions, operator actions and Process instances at both supported desktop widths. Inspect the expanded screenshots with realistic identifiers and raw records; a no-overflow assertion alone cannot detect an unreadable narrow column.

Automated measurements prove geometry, interaction, and state rather than subjective polish. Human browser review remains appropriate for material design changes, while the optional screenshot is a convenience rather than a regression contract. `@axe-core/playwright` is not selected: it would require its own pinned dependency and licence review and could only add an audit, never replace keyboard, focus, role, name, and state behavior tests.

## Exclusions

This specification does not select a themed component framework, utility-CSS framework, CSS-in-JS runtime, generalized form library, chart library, virtualization, SSR, persistent draft store or design-token build system. The 2026-09-27 routing adoption supersedes only the former router exclusion. It does not copy CIB Seven styling or require parallel viewport-specific DOM trees when responsive CSS can preserve one accessible structure.

## References

- [React Aria getting started](https://react-spectrum.adobe.com/react-aria/getting-started.html) documents custom styling, class names, and interaction-state data attributes.
- [React Spectrum layout guidance](https://react-spectrum.adobe.com/v3/layout.html) provides established responsive Grid and Flex principles without becoming a project dependency.
- [BPM platform UI/UX and information-architecture research](research/BPM-PLATFORM-UI-UX-INFORMATION-ARCHITECTURE-RESEARCH.md) owns the product comparison and pattern evidence.
- [BPM platform information architecture specification](BPM-PLATFORM-INFORMATION-ARCHITECTURE-SPEC.md) owns workspace and flow decisions.
- [Architecture](ARCHITECTURE.md#user-interface) owns the selected packages and package boundaries.
