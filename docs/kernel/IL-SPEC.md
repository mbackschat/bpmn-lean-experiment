# Kernel IL specification

## Status

Adopted kernel owner document (W0 extraction, 2026-11-09). The kernel modules it cites are the executable authority; where they differ, the difference is a defect of one of them.

The kernel IL is the program both kernels execute: one immutable, serializable, project-owned record per deployed definition, fixed in shape for every row of the [coverage target](../PRACTICAL-CIB7-COVERAGE-TARGET.md). [`Kernel/IL/Types.lean`](../../Kernel/IL/Types.lean) and [`Kernel/IL/Types/Options.lean`](../../Kernel/IL/Types/Options.lean) are the authority for every record and field; this document states the wire encoding, the shape at the level a producer or consumer needs, and the rules that keep the shape stable while admission widens. The [proposal's IL section](ARCHITECTURE-SPEC.md#il) owns the design rationale.

## Position in the pipeline

The exact BPMN XML bytes stay the provenance root and the CIB oracle's only input; CIB never consumes the IL ([decision][il-decision]). [`@bpmn-lean/bpmn-source`](../../packages/bpmn-source/src/kernel-reader/index.ts) parses the bytes, preserves them with their digest, and reads the model into the IL directly, refusing only what it cannot read faithfully (parse failure, a parser warning, which includes a duplicate identifier, preservation, an unknown element, attribute or extension, a dangling reference) with a `source.*`, `parser.*` or `reader.*` code. Every semantic refusal belongs to `Kernel.Admission`: admission decides whether the program lies inside the admitted surface, and is a separate step from reading. Generated code is never the authoritative representation of a model; both kernels execute this data.

Lessons that still bind the representation ([lessons][il-lessons]): identifiers and variants stay domain-typed in Lean and explicitly discriminated on the wire; the kernel's evaluators replace per-variant evaluators rather than delegating to them; and malformed structure, unsupported source, admission refusal, rejected input, semantic failure and harness failure stay distinct result classes, no `unknown` value standing in for an invalid program.

## Encoding

The wire form is Lean's derived JSON encoding of the IL types ([`Kernel/IL/Codec.lean`](../../Kernel/IL/Codec.lean)); the TypeScript kernel's [codec](../../packages/kernel/src/il/codec.ts) reproduces both its encoding and its acceptance, and a round-trip fixture per schema variant keeps them equal (guard 11).

- A structure is an object keyed by field name. Encoders write every field; a decoder reads an absent field as `null`, so an absent `Option` field is `none` and any other absent field is a decoding error.
- A nullary constructor is a string (`"parallel"`, `"none"`); a constructor with arguments is `{"<constructor>": {"<argument>": …}}`, each argument present even when it is an `Option`.
- `ElementId` and `FlowId` are plain strings.
- A data `Value` uses the scenario contract's `variableValue` form `{"kind": …, "value": …}` with kinds `null`, `boolean`, `integer`, `decimal` (`coefficient` as a decimal string, `scale` a natural), `double` (`bits`, the IEEE 754 binary64 bit pattern as a decimal string), `date` (`epochMs`, milliseconds since the Unix epoch as a signed decimal string, a Java `long`), `string`, `stringList`, `list` and `map` (entries `{name, value}` in order). `double` and `date` are shapes A3 fills: admission refuses a literal one (`value.double`, `value.date`), the value domain rejects one in any input (`value-outside-domain`), and every site that would read one stops as `unsupported` `value-kind`. `Value` is the one nested inductive: kernel logic never recurses through a business value.
- Two limits are JavaScript's: the TypeScript decoder refuses integers outside the safe range and cannot tell `1` from `1.0`.
- The reviewed artifact-admission rule is strict: a duplicate decoded key, an unpaired surrogate, an unknown or missing field and unconsumed input are refused ([strict JSON][lcd-json]). Both decoders follow it: the Lean decoder re-encodes what it read and refuses any difference (`Kernel.IL.Codec.strictly`), the TypeScript decoder parses strictly (`parseStrict`).

## Program

| Field | Content |
|---|---|
| `identity` | `processId`, `namespace`, `sourceSha256` of the exact bytes, `profile` (an identifier the kernel never reads), `deployment`, and the root process definition's host-given `version` and `camunda:versionTag` (`versionTag`), which nothing reads until a row selects the root by them |
| `options` | the profile's `ProfileOptions` ([below](#profile-options)) |
| `elements` | the flat element table, every element and boundary of the root and called processes |
| `flows` | Sequence Flows: `id`, `source`, `target`, optional `condition` expression, `immediate` (BPMN's `isImmediate`, absent read as true; `false` is refused under every profile as `flow.notImmediate`, CIB-LIM-0073) |
| `variables` | the item names the root process declares (Properties, Data Objects, its own Data Inputs and Outputs; a Data Object reference declares none), declared at the instance root before any value is bound (BPMN 2.0.2 §10.4.1) |
| `processes` | the called processes the program carries: bound `definition` (`DefinitionRef`), process-level `children`, declared `variables`, `executable`, `declarations` |
| `executable` | the root process's `isExecutable` (Table 10.1), absent read as `false` |
| `declarations` | the root process's ItemAwareElements at any depth, each an `ItemDecl`: Properties, Data Objects, the Data Inputs and Outputs of its own, its Activities' and its throw Events' specifications and of its Multi-Instance loops, and a None start's Data Outputs; a Receive Task's and a triggered catch Event's Data Outputs stay on their records. An `ItemDecl` is an `id`, the `name`, the `itemRef`, its own `collection` flag (`none` for a Property, which has none) and `unboundReference`, which marks a Data Object Reference without its Data Object that an association or loop names, declared in its own name and refused (`data.objectReferenceUnbound`), and `unassociated`, which marks an Activity's Data Input no Data Association or `loopDataInputRef` binds or Data Output none or `loopDataOutputRef` reads, refused (`data.ioUnassociated`); an `ItemRef` is the referenced ItemDefinition's `id` and `isCollection` (Table 8.47), resolved where the reference stands. Admission compares them ([data semantics](semantics/DATA-SEMANTICS-SPEC.md#scope-data)) |
| `retainedExtensions` | the extensions no reading consumed (AD1's inert tier), in document order: every unconsumed CIB attribute or extension element and every attribute or extension element of another namespace on an element with an identifier, each its expanded `name`, `elementType` (the moddle type, such as `bpmn:Process`), source `element` and `form`, and no value text, since only an item without effect may pass; an extension element is retained whole; admission refuses every one outside the profile's inert table `inertExtensions` (`extension.retained`) |
| `deploymentFacts` | the source forms CIB refuses deploying although BPMN 2.0.2 or the Camunda extension schema allows them, in content the IL carries nothing else of, in source order: each a `DeploymentFactKind` (a root Signal repeating a name, without `id` or without `name`, a root Error or Escalation without `id`, a root Message or Signal name no JUEL parse reads, a second Collaboration, a `BPMNPlane`, `BPMNShape` or `BPMNEdge` without `bpmnElement`, a second `camunda:inputOutput` or `camunda:formData` of one element, a `camunda:inputOutput` on an Event Sub-Process, a form field's `validator` constraint without a `config` and a constraint no default validator has) and the source `element` it is about, absent without an identifier. The reader records them under every profile; admission refuses the first under `deploymentErrors` `cibDeployment` with its kind's `deployment.` code and reads none under `bpmnValidity` ([CIB-LIM-0075](../CIB-BPMN-RELATION-REGISTER.md#cib-lim-0075--cib-refuses-deploying-forms-bpmn-202-or-the-camunda-schema-allows)) |

The table is flat and identifier-keyed: a Scope names its children and a flow its endpoints by identifier, and no IL or state type is a nested or mutual inductive. A parentless element belongs to the root process unless a called process lists it. `Header.id` is unique in the program, so two versions of one called definition coexist; `origin.sourceId` is the identifier the model's author wrote, which publication shows.

### Elements

Every element is `{"<kind>": {"header": …, "payload": …}}`; the header is `id`, `origin` (`definition`, `sourceId`), `sourceType` (the BPMN element type, which semantic publication shows) and `parent`. No constructor carries positional fields beyond header and payload (guard 9).

| Kind | Payload |
|---|---|
| `activity` | `work` and the shared `envelope` |
| `scope` | `kind` (`embedded`, `transaction {method}`, `eventSubProcess {start, interrupting}`), `children`, `localVariables`, `items` (the Properties and Data Objects it declares; a Data Object reference declares none, it names its Data Object's item), `envelope` |
| `event` | `role` (`catch {subscription}`, `throw {record}`, `linkCatch {name}`, `linkThrow {name}`), `placement` (`intermediate`, `finish`), `incoming`, `outgoing`, `alternativeThrows` (a Multiple throw's records after the first), `definitionRefs` (the root-level EventDefinitions a throw names, refused as `event.definitionRef`), `envelope` (`EventEnvelope`, below) |
| `gateway` | `kind` (`exclusive {candidates, default}`, `parallel`, `inclusive {candidates, default}`, `eventBased {instantiation}` with `none`, `exclusive` or `parallel`), `incoming`, `outgoing`; candidates keep document order, a flow's condition lives on the flow, and an Event-Based Gateway's arms are the targets of its outgoing flows; `envelope` (`EventEnvelope`, below) |
| `start` | optional `subscription`, `outgoing`, the `camunda:initiator` name (admitted on a root process's start only under `Initiator.installsActor`, else refused as `start.initiator`; refused under every profile when empty as `start.initiator.blank`, on a called process's start as `start.initiator.called`, when two starts of one process name different variables as `start.initiator.conflicting`, and on a Sub-Process's or Event Sub-Process's start, which CIB ignores, `BpmnParse.java:955-959`, as `start.initiatorScope`) a `form` (`FormMetadata`, below) and an `envelope` (`EventEnvelope`, below); root or Event Sub-Process placement follows from the parent |

The shared activity envelope, on Activity and Scope alike: `incoming` and `outgoing` (implicit merge and split), input and output `Mapping`s, `boundaries` (each `id`, `subscription`, `interrupting`, `outgoing`), optional `multiInstance`, the `compensationHandlers` its Associations name (admission admits one, `compensation.handlerCount`) and those `compensationAssociations`, each a `handler` with the Process or Sub-Process that declares it (`declaredIn`), whose placement admission checks (`compensation.associationScope`), the `forCompensation` mark (BPMN `isForCompensation`), optional `defaultFlow`, the transaction-boundary marks `asyncBefore` and `asyncAfter`, which on a Multi-Instance Activity mark its body, every `camunda:failedJobRetryTimeCycle` text (`retryCycles`), and an optional `standardLoop` (`loopCondition`, `testBefore`, `loopMaximum`, refused as `activity.standardLoop`).

The `EventEnvelope` of a start, an intermediate catch or throw, an End, a boundary (`Boundary.envelope`) and a Gateway holds what CIB parses on each as it does on an Activity: the transaction-boundary marks `asyncBefore` and `asyncAfter`, `camunda:exclusive` (`exclusive`, absent as `none`), every `camunda:failedJobRetryTimeCycle` text (`retryCycles`), and the `camunda:inputOutput` parameters (`inputs`, `outputs`, each one list in document order whose structured parameters are mappings with a `structured` source), which the reader fills only on an intermediate catch or throw and an End, where CIB parses them. Admission refuses each until a row gives it meaning (`Admission.Work.eventEnvelope`: `event.inputOutput.endOutput` for an End's output parameter, which CIB refuses at deployment, `event.inputOutput`, `job.retryCycleRepeated`, `job.exclusive`, `job.retryCycle`, then `job.asynchronous.start`, `.event`, `.boundary` or `.gateway` by position); an Event-Based Gateway marked `asyncAfter` is refused first as `gateway.eventBased.asyncAfter`, as CIB refuses it at deployment.

`MultiInstance` is `mode`, `count` (`collection` or `cardinality` expression), `elementVariable`, `completionCondition`, `inputDataItem`, `outputDataItem` and `outputCollection`, read through the Data Associations; the loop characteristics' own transaction-boundary marks `asyncBefore` and `asyncAfter`, which mark each instance (CIB-EXT-0027); the literal `loopDataInputRef` and `inputDataItemName`, which `multiInstanceBinding` may select instead (CIB-INT-0014); the folded Data Associations themselves (`associations`), each a `Mapping`, since the names take only a first source; and the Events its instances throw as they complete (BPMN 2.0.2 Tables 10.29 and 10.31): `behavior` (`none`, `one`, `all` or `complex`), the EventDefinition ids `oneBehaviorEventRef` and `noneBehaviorEventRef`, and the `complexBehaviors`, each a `condition` expression and whether it names its ImplicitThrowEvent (`throwsEvent`), all refused at admission but `all` without references or definitions.

`Work` is one of `none`, `manual`, `user` (name, assignee, candidate users and groups, its `form`, due and follow-up dates, priority, description), `receive` (a Message trigger, `instantiate`, the `dataOutputs` of its `ioSpecification`, each an `ItemDecl` ([Program](#program)), and the count of its `outputSets`), `service` (protocol, operation, whether the declared implementation keys them (OD1), the declared implementation's family and text, the delegate or expression root, result variable, field injections, and whether a Task's `bpmnLean:taskDefinition` extension declared it), `send` (binding, delegate root, field injections, recipient, correlation, Message and Operation references), `script` (format, source, result variable), `rule` (decision, result variable, binding, result mapping), `call` (called element, binding, tenant, its business keys in document order, and one `VariableCopy` list per direction, below).

`FormMetadata` is the one form record of a User Task and a start Event, as CIB's one `DefaultFormHandler` reads both: the `camunda:formKey` as a `ValueSource` (`key`: a literal, or an expression when the text holds an expression marker, as CIB parses it into an `Expression`), the `(id, type)` pairs of its form fields (`fields`) and its `camunda:formRef` (`ref`, refused as `work.user.formRef` and `start.formRef`). One admission rule reads it for both holders (`Admission.Work.form`: an expression key, a reference, a field without id or of a type beyond `string`, `long`, `boolean` and `date`, each with its holder's code). A start's form is admitted only on the start CIB takes as its process's initial one (its None or Timer start, else its only start; `start.form.notInitial` elsewhere, under every profile) and only under `StartForm.initialMetadata` (`start.form`). Every other detail of a `camunda:formData` block is inert and carried nowhere ([Work semantics](semantics/WORK-SEMANTICS-SPEC.md)).

### Subscriptions and throws

A `Subscription` is a trigger plus output mappings, the triggers of a Multiple Event's later definitions (`alternatives`), its `parallelMultiple` mark, the root-level EventDefinitions it names (`definitionRefs`) and the `dataOutputs` of a catch; the Event's job settings live on its `EventEnvelope`. Triggers: `timer` (`duration`, `date` or `cycle` with dialect `iso8601` or `cron`, each a `ValueSource`), `message` (`messageRef : Option String` addresses the Message and is `none` for an unspecified one; `name : Option ValueSource` is the description or, under a profile that addresses by name, the CIB address; correlation criteria `{key, value}`, `interfaceRef`, `operationRef`, and `itemRef`, the Message's ItemDefinition as an `ItemRef`), `signal` (name), `condition` (expression, variable name, variable events), `error` (code or catch-all, code and message variables), `escalation` (code or catch-all, code variable), `compensation`, `cancel`.

A throw record is `none`, `message` (optional binding, delegate token, payload mappings, and what CIB would run for it as a Service Task, each refused: a declared `implementation` other than a delegate expression, `resultVariable`, execution `listeners`; its `camunda:inputOutput` parameters and asynchronous continuations are the Event's, on its `EventEnvelope`), `signal` (name, payload as a `VariableCopy` list, business key, `asynchronous`), `error` (optional code, optional message), `escalation` (optional code), `compensation` (optional `activity`, `waitForCompletion`), `cancel` or the Terminate End Event's record.

A Multi-Instance wrapper is `mode` (`sequential`, `parallel`), `count` (`collection` or `cardinality` expression), element variable, completion condition, input and output data items and output collection. When a sequential wrapper reads its collection is the profile's `multiInstanceCollection`.

### Expressions and mappings

An `Expression` is `literal {value}`, `simpleBoolean {body}`, `variable {name}`, `foreign {language, source}` or `unread {form}`, a form the kernel reads no text of: an `informal` BPMN `tExpression`, a `resource` condition, or an `unsourced` Data Association. The kernel evaluates the first three, the [Simple Boolean subset](../SIMPLE-BOOLEAN-EXPRESSION-DECISION.md) being `literal`, `isPresent`, `isNull` and `stringEquals`; `foreign` carries any other language's text for the evaluator a later profile selects, and admission refuses it today. A `ValueSource` is a `literal` string or an `expression`. A `Mapping` is `target := source` with a `dialect` (`dataAssociation`, `ioParameter`, `callVariable`) that settles what an unavailable source means, a Data Association's `sources` and the `scopeLocal` mark of a `local` Call copy; [data](semantics/DATA-SEMANTICS-SPEC.md) owns that meaning. Its source is a `MappingSource`: `expression {body}`, or `structured {nodes}` for a `camunda:inputParameter` or `outputParameter` whose value is a `camunda:list`, `map` or `script`, which stays at its document position in the envelope's one input or output list as CIB runs it (`BpmnParseUtil.java:89-148`). The nodes are one table of `ParameterNode`s, the root last: `value {body}`, `list {items}` and `map {entries}` naming other nodes by index, `script {payload}` (its `scriptFormat`, `""` when absent), and `several {values}` for a parameter or map entry holding more than one child element, which CIB refuses deploying (`BpmnParseUtil.java:152-163`); a `ParameterEntry` is the map key as written (`key`, `""` when absent), the same key read as an expression (`keyValue`, as CIB reads it, `BpmnParseUtil.java:190`) and its value's node. The reader refuses the content CIB's parse ignores (`reader.unknownExtension`, naming the element holding the parameters): a map child other than `entry`, child elements of a text value, and non-blank text beside a container's or holder's child elements. Hooks evaluate a structured source through `construct`, `unsupported` by default, which the reference registry fills with `Feature.Data.construct` (CIB-EXT-0063). Admission admits one whose leaves and literal keys pass the scalar rule and whose table lies within the program's bounds, and refuses a key expression, a script, a table beyond the bounds, a holder of several values, a malformed table and one in any dialect but `ioParameter`, which no syntax writes ([data](semantics/DATA-SEMANTICS-SPEC.md#restrictions)); under `cibDeployment` it first refuses CIB's deployment errors (`deployment.parameter.*`, CIB-LIM-0086).

A `VariableCopy` is one `camunda:in` or `camunda:out` entry of a Call, or one `camunda:in` of a Signal throw: `copy {mapping}` or `allVariables {scopeLocal}` for `variables="all"`. Each direction is one list in document order, repeats and each entry's `local` mark kept, since CIB applies the entries in that order (`BpmnParse.java:4070-4093`, `CallableElement.java:127-135`); a Call's Data Associations come first as copies. Admission refuses an `allVariables` entry on a Call (`work.call.propagateAll`, after `mapping.local` for a local one) and a local one on a Signal throw (`throw.signal.localVariables`).

### Profile options

One enumerated field per decision point the kernel branches on, each defaulting to the standards reading; `relations` lists the profile's register identifiers as provenance. The kernel never compares a profile identifier (guard 7). The semantics documents own each option's meaning and the register entry that selects the non-default value.

| Field | Values (default first) |
|---|---|
| `evaluator` | `simpleBoolean`, `juel` |
| `submission` | `outputSet`, `installsVariables` |
| `scopeChainSubmissionBytes` | `null` or a byte limit |
| `bounds` | the value domain's bounds (`containerLevels` 4, `containerMembers` 32, `valueNodes` 256, `canonicalBytes` 16,384, `textBytes` 1,024, `instanceIdentityBytes` 1,024 by default; a Call refuses a called instance whose identifier would exceed `instanceIdentityBytes`, `instance-identity-bound`, OD14), carried with the program so an instance keeps the bounds it started with (HD7 of the [rewrite proposal](../REWRITE-2-PROPOSAL.md)); the Lean `Bounds` defaults are their one owner, and a guard fails a copy elsewhere that disagrees |
| `undeclaredWrite` | `refused`, `atInstanceRoot` |
| `errorPathOutputs` | `none`, `mapped` |
| `technicalFailure` | `hostFailure`, `incident` |
| `incidentProcessCancellation` | `false`, `true` |
| `continuationFailure` | `rolledBack`, `incident` |
| `conditionOrder` | `afterOutputs`, `beforeOutputs` |
| `messageCorrelation` | `modeledKey`, `apiCriteria` |
| `deliveryVariables` | `mappedOnly`, `installs` |
| `multiInstanceFinalBody` | `conditionEveryCompletion`, `modeSpecific` |
| `multiInstanceOutputs` | `aggregates`, `none` |
| `compensationOrder` | `dependency`, `allAtOnce` |
| `compensationHandlerFailure` | `failsInstance`, `selected {code}`, `propagatesFromHandler` |
| `implicitCompensation` | `refused`, `everySubProcess` |
| `errorExitCompensation` | `drops`, `compensatesContained` |
| `multiInstanceCompensation` | `perSubProcessInstance`, `perInstance` |
| `transactionMethods` | `compensateOnly`, `compatibilityAsCompensate` |
| `compensationReferenceScope` | `visible`, `eventSubProcessParent` |
| `abnormalScopeEnd` | `withoutOutflow`, `completesNormally` |
| `unhandledError` | `failsInstance`, `endsThrowingPath` |
| `errorCatchVariables` | `refused`, `eventScope` |
| `callBindingTime` | `programAssembly`, `invocation` |
| `timerZone` | `null` or a zone name |
| `multiInstanceBinding` | `dataAssociations`, `loopReferences` |
| `effectResultValues` | `outputSet`, `activityLocals` |
| `outputContext` | `submission`, `activityScope` |
| `multiInstanceCollection` | `entrySnapshot`, `sequentialReread` |
| `configuredTask` | `externalWork`, `refused` |
| `deploymentErrors` | `bpmnValidity`, `cibDeployment`: whether admission also refuses the forms CIB refuses deploying although BPMN 2.0.2 or the Camunda schema allows them (AD7), the facts of `Program.deploymentFacts` and the empty `source`, `sourceExpression` or `target` of a `camunda:in` or `camunda:out` copy, each with its own `deployment.` code; selected by CIB-LIM-0075 |
| `handlerEscalation` | `passesHandler`, `reentersHandler` (refused as `profile.handlerEscalation.reentersHandler`; both readings stay refused at run time as `escalation-rethrow-reenters-handler`) |
| `taskDescription` | `informational`, `published` (CIB-EXT-0050: a User Task's `documentation`, carried as `UserWork.description`, is evaluated as a Task field when the task opens and published as its description; an expression is refused as `work.user.description` under Simple Boolean) |
| `soleConditionalOutflow` | `refused` (as `flow.soleConditionalOutflow`), `evaluated` (CIB-EXT-0053) |
| `startOutflow` | `required` (a start Event no flow leaves is refused as `start.withoutOutflow`), `endsPath` (CIB-EXT-0054) |
| `levelEnd` | `required` (a level with a start Event and no End Event is refused as `start.withoutEnd`), `implicit` (CIB-EXT-0055) |
| `linkCatchInflow` | `refused` (as `link.catchWithIncoming`), `passesOn` (CIB-EXT-0056) |
| `gatewayFlows` | `mergeOrSplit` (a Gateway that neither merges nor splits is refused as `gateway.neitherMergeNorSplit`), `passThrough` (CIB-EXT-0057) |
| `calledBusinessKey` | `refused` (a Call's business key is refused as `work.call.businessKey`), `evaluated` (CIB-EXT-0059: the called instance's key, evaluated after the Call's inputs) |
| `implementationKeys` | `refused` (a declared CIB implementation no binding matches is refused as `work.service.unboundImplementation` or `throw.message.unboundImplementation`, CIB-LIM-0051), `opaque` (CIB-EXT-0061, OD1: its family descriptor is a handler key) |
| `startForm` | `refused` (an initial start's form is refused as `start.form`), `initialMetadata` (CIB-EXT-0060: admitted as passive metadata of the definition under the User Task form's rule); a form on any other start is refused under both as `start.form.notInitial` |
| `initiator` | `refused` (a process-level start's `camunda:initiator` is refused as `start.initiator`), `installsActor` (CIB-EXT-0062: every root instance begins with the variable a start of its process names, bound to the start input's `issuer.userId`, or `null` without an issuer, before the start variables) |
| `structuredParameters` | `refused` (a `camunda:inputParameter` or `outputParameter` whose value is a `camunda:list`, `camunda:map` or `camunda:script` is refused as `mapping.structuredParameter`), `built` (CIB-EXT-0063: its value is built from its node table at its document position) |
| `defaultRetryCycle` | `null` or CIB's engine-wide `failedJobRetryTimeCycle` text (refused as `profile.defaultRetryCycle` until the job model reads it, AD8) |
| `inertExtensions` | AD1's inert table: the element type, expanded name and form (attribute or element) of each retained extension admission lets pass, derived by the reader from the selected relations, one register entry per item |

## Inputs

The kernel step takes one input per call ([`Kernel/State/Input.lean`](../../Kernel/State/Input.lean)), decoded from the scenario contract by [`Kernel/IL/Codec/Stimulus.lean`](../../Kernel/IL/Codec/Stimulus.lean): `start` (instance id, start Event, variables, trigger, business key), `command` (occurrence identity and one of `completeUserTask`, `retryIncident` and `cancelIncidentProcess` (each with the expected incident generation; a retry also with CIB's `retries`, default 1, and an optional due time `dueMs`, rejected as `incident-retry-count` unless one and as `incident-retry-due` when present until the job model reads them), `setVariables`, `removeVariables`), `deliver` (occurrence identity, Message channel or Signal name, correlation, payload), `timerFire` (occurrence identity, logical time) and `effectResult` (occurrence identity, success with outputs, business failure with code, message and outputs, or technical failure with an optional message, kept as the incident's `cause`). Every input carries an optional logical time `atMs`; logical time is an input, never a wall clock. An occurrence identity is process instance, element and activation. A Message channel is `operationMessage`, `directMessage` or `unspecifiedMessage`.

Every input, and the population's publication, broadcast and Conditional evaluation, carries an optional `issuer` (`Issuer` in [`Kernel/State/Wait.lean`](../../Kernel/State/Wait.lean)): the user the call is authenticated as, a `userId` and optional `groupIds`, CIB's `IdentityService#setAuthentication(userId, groupIds)`, whose absent group list differs from an empty one; absent is an unauthenticated call. The step reads it into `Ctx.issuer` and evaluates every expression of the input through `Hooks.evaluate issuer`, which the JUEL evaluator ignores. An issuer on `timerFire` or `effectResult`, which CIB runs as its job executor with no user (`ExecuteJobsCmd.java:92-123`), is rejected `issuer-not-admitted`; one naming CIB's reserved identifier `*` as user or group `issuer-reserved-id`; one whose user or a group exceeds the text bound or whose groups exceed the member bound `issuer-outside-domain`. An effect the input opens records the issuer (`EffectDetail.issuer`), and a Signal it throws carries it to the population (`BroadcastIntent.issuer`), which passes it to every delivery and start of the Signal; neither records one behind its own asynchronous boundary (an `asyncBefore` effect Activity, an asynchronous Signal throw), and an input whose closure already crossed a boundary before the effect or throw is `unsupported` `issuer-after-async-boundary` (dynamic-only), since the kernel does not track which continuation a later unit belongs to. Kernel state is published without the issuer. Under `Initiator.installsActor` a start input's issuer is also the value of its root process's `camunda:initiator` variable (`Step.startVariables`): bound first, so a start variable of the same name replaces it, and `null` for a start without an issuer, a population Timer start's included.

## Refusal by field

The IL carries the full shape of every row now; admission widens per track. A field outside the admitted surface is refused by `Kernel.Admission` with a stable refusal code, never left out of the type ([forward-compatible restrictions](../../CLAUDE.md#forward-compatible-restrictions)), so admitting it later widens the surface without reinterpreting any accepted program. Three guards hold the rule: every IL field is read by a non-codec declaration or refused with a code (guard 19); every runtime `unsupported` code has a matching admission refusal for the same shape or is marked dynamic-only at its site (guard 20); and every coverage row has a traceability entry and a decoding fixture (guard 21, [row traceability](ROW-TRACEABILITY-MAP.md)). [Admission](semantics/ADMISSION-SEMANTICS-SPEC.md) lists the codes.

## Superseded representation

The old Semantic Process IL lowered admitted BPMN to mechanism operations over control places, with per-profile operation multisets, cardinalities and well-formedness ([program][il-program], [well-formedness][il-wf], [supported slice][il-slice], [excluded surface][il-excluded]). The owner direction of 2026-11-08 replaced it with the element table above, because one constructor per variant matched closed-world across every layer was the dominant cause of the slowdown ([proposal](ARCHITECTURE-SPEC.md#why-delivery-slowed)). What carries over:

- Structural validity belongs to the reader: a duplicate identifier is refused as `parser.warning` (moddle reports it as a parser error), a dangling reference as `source.reference`, malformed containment as `source.containmentCardinality`. Admission rules per field take the place of the old per-profile operation, control-place and topology cardinalities, and the coverage target takes the place of the supported slice and excluded surface.
- The old graph policies (reachability of every operation from initiation, co-reachability to completion, whole-graph acyclicity except a declared resumption cut) have no counterpart in the kernel: it admits cycles and unreachable elements, and a dangling reference that reaches the kernel fails at run time as a semantic failure.
- The old operational semantics ([operational semantics][il-ops]) are restated per construct in the semantics documents:

| Old construct | Owner |
|---|---|
| Initiation by none, Message and Timer start | [subscriptions](semantics/SUBSCRIPTIONS-SEMANTICS-SPEC.md) |
| User Task wait, Activity data-input and output User Tasks | [work](semantics/WORK-SEMANTICS-SPEC.md), [data](semantics/DATA-SEMANTICS-SPEC.md) |
| Sequential Multi-Instance User Task | [multi-instance](semantics/MULTI-INSTANCE-SEMANTICS-SPEC.md) |
| Relative timer wait, Message subscription wait, event race arming and winner | [subscriptions](semantics/SUBSCRIPTIONS-SEMANTICS-SPEC.md), [flow](semantics/FLOW-SEMANTICS-SPEC.md) |
| Interrupting Message Event Sub-Process | [scopes](semantics/SCOPES-SEMANTICS-SPEC.md) |
| External effect wait, data mapping and typed business error | [work](semantics/WORK-SEMANTICS-SPEC.md), [propagation](semantics/PROPAGATION-SEMANTICS-SPEC.md) |
| Parallel duplication and synchronization, Exclusive merge, conditional choice, Inclusive selection and synchronization | [flow](semantics/FLOW-SEMANTICS-SPEC.md) |
| Definition-scope entry and completion | [scopes](semantics/SCOPES-SEMANTICS-SPEC.md) |
| Compensation Event Sub-Process parent snapshots | [compensation](semantics/COMPENSATION-SEMANTICS-SPEC.md) |
| Called-Process invocation and return | [work](semantics/WORK-SEMANTICS-SPEC.md) |
| Error throw and direct-parent interruption | [propagation](semantics/PROPAGATION-SEMANTICS-SPEC.md) |
| Internal scheduling | [publication and observation](semantics/PUBLICATION-AND-OBSERVATION-SEMANTICS-SPEC.md) |

## Sources

[il-decision]: https://github.com/mbackschat/bpmn-lean-experiment/blob/38e4ba63/docs/SEMANTIC-PROCESS-IL-SPEC.md#decision
[il-lessons]: https://github.com/mbackschat/bpmn-lean-experiment/blob/38e4ba63/docs/SEMANTIC-PROCESS-IL-SPEC.md#lessons-applied-from-the-rejected-a12-core-il
[il-program]: https://github.com/mbackschat/bpmn-lean-experiment/blob/38e4ba63/docs/SEMANTIC-PROCESS-IL-SPEC.md#semantic-process-program
[il-ops]: https://github.com/mbackschat/bpmn-lean-experiment/blob/38e4ba63/docs/SEMANTIC-PROCESS-IL-SPEC.md#operational-semantics
[il-wf]: https://github.com/mbackschat/bpmn-lean-experiment/blob/38e4ba63/docs/SEMANTIC-PROCESS-IL-SPEC.md#well-formedness
[il-slice]: https://github.com/mbackschat/bpmn-lean-experiment/blob/38e4ba63/docs/SEMANTIC-PROCESS-IL-SPEC.md#supported-slice
[il-excluded]: https://github.com/mbackschat/bpmn-lean-experiment/blob/38e4ba63/docs/SEMANTIC-PROCESS-IL-SPEC.md#excluded-surface
[lcd-json]: https://github.com/mbackschat/bpmn-lean-experiment/blob/38e4ba63/docs/archived/LEAN-COMMENT-DISCIPLINE-PROPOSAL.md#strict-json-and-artifact-admission
