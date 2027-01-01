# BPM platform structured Human Work specification

## Status

**Implemented, independently closure-reviewed, and evidence-closed.** M6 provides regular field types, flat arrays, multiple resolution actions, and action-dependent input. Form schemas, validation, and computations belong to Product 2 and may grow toward JSON Schema-scale complexity or beyond through Zod. Human Task execution semantics follow BPMN 2.0.2 rather than importing CIB Seven form behavior into Lean, the Semantic Process IL, the semantic core, or Temporal Workflow state. The Product 1 semantic checkpoint and Product 2 catalog, validation, completion, retained-model, responsive browser, and bundle-boundary lanes are green. [The receipt](#independent-cold-review-receipt) records the approved proposal, checkpoint, closure, and correction targets.

This specification supersedes only the bounded first-form exclusions in [the platform proposal](BPM-PLATFORM-PROPOSAL.md#task-interaction) and [the existing Human Work specification](BPM-PLATFORM-HUMAN-WORK-SPEC.md#required-optional-and-excluded-functionality); that specification remains authoritative for claim, release, exact completion transport, authorization, and Work audit. [PLAN.md](PLAN.md) owns sequencing, the [`implementation-status-owner:BPM-PLATFORM`](BPM-PLATFORM-IMPLEMENTATION-MAP.md) owns the implemented boundary, [the Human Tasks and forms research](research/HUMAN-TASKS-AND-FORMS-RESEARCH.md) owns source-grounded findings, and [the diagram presentation decision](BPMN-DIAGRAM-PRESENTATION-DECISION.md) owns the Product 2 BPMN parser exception generalized here.

The implemented [shared-persistence addendum](BPM-PLATFORM-SHARED-PERSISTENCE-AND-PROJECTION-PROPOSAL.md) stores the same canonical exact-source-bound Human Task catalog in Definitions-owned PostgreSQL rows. The shared reading of an instance joins that catalog through the exact deployed source identity, and the instance-scoped current-task read still precedes structured validation and completion. No form, value, action, or Product 1 contract changes.

## Decision

M6 adds one immutable, definition-bound Human Task catalog owned and derived by Product 2 from the exact admitted BPMN source bytes retained by Definitions. The catalog is a non-semantic projection of one project rendering extension placed under BPMN's standard optional `UserTask.renderings` hook. Product 2 stores that catalog with the deployed definition version, validates a strict structured-form submission through a versioned Zod-backed contract, computes one canonical process-variable patch, and sends that patch through the existing content-bound completion command. Product 1 executes only the patch. It does not know the catalog, fields, labels, requiredness, actions, visibility, Zod, or form computations.

The retained `bpmn-2.0.2` profile adds only the generic process-value kinds needed by its process model: safe integers and ordered string lists. The identifier names both the BPMN baseline and the project extension rather than claiming that BPMN standardizes the value wire or the form. Those values remain ordinary atomic Process-variable values. The semantic core preserves list order and multiplicity but does not inspect members for form options, derive a resolution action, validate field relationships, or interpret a form schema. For Product 2 claim authorization, the profile reuses only the already classified literal candidate-group overlay `CIB-EXT-0011`; it does not select the CIB form relationship `CIB-EXT-0012`.

## Scope

Required functionality is one ordered structured form with Text, Boolean, Integer, Date, Single choice, and Multiple choice fields; literal defaults; bounded validation; two or more ordered resolution actions; action-dependent visibility and requiredness; a plain-text task description; static Product 2 worklist priority; exact definition binding; strict server-side Product 2 validation; canonical completion-patch computation; one retained real-world model; and complete Product 1 plus Product 2 journey evidence.

Optional functionality is presentation-only grouping, destructive-action styling from a closed intent, and a wider responsive layout that preserves the same accessible control order.

Excluded functionality is a visual form builder; separately deployed or remote forms; `latest` binding; arbitrary expressions or scripts; remote options; field-to-field computation; general nested JSON admission; decimal or date-time semantics; files; rich text; drafts; comments; attachments; multiple candidate identities; delegation; mutable priority; due and follow-up dates; timers or escalation; general Tasklist compatibility; and BPMN InputOutputSpecification, DataInput, DataOutput, InputSet, OutputSet, or Data Association execution. Those standard data mechanisms remain conforming but deferred and cannot be inferred from the existing direct Process-variable patch.

## Ownership boundary

```text
exact admitted BPMN source bytes retained by Definitions
    |
    +--> Product 1 checked graph --> Semantic Process IL --> semantic core --> Temporal
    |
    +--> Product 2 definition-source projection boundary
                     |                         |
              diagram projection      immutable HumanTaskCatalogV1
                                               |
                                       Product 2 definitions
                                                            |
                                                   Zod validation/computation
                                                            |
                                          canonical submittedValues patch
                                                            |
                                                existing completion command
```

Product 1 semantic compilation and Product 2 catalog projection independently consume the same digest-bound source bytes retained by Definitions after successful engine admission. The Semantic Process program is executable authority. The Human Task catalog is Product 2 definition metadata and has no semantic authority. Product 2 may join it to an open task only through the exact deployed definition version and the engine-published BPMN element ID. A semantic compilation can succeed even when no supported rendering catalog exists, as BPMN explicitly makes Rendering optional and does not require an implementation to support a declared rendering method. The Product 2 M6 deployment route separately requires a valid supported catalog before offering structured Human Work.

M6 replaces the DI-specific `platform/foundation/bpmn-presentation` package boundary with one cohesive Product 2 `bpmn-definition-projection` boundary. That boundary owns the repository's sole Product 2 private BPMN parser graph and exposes two closed, independently testable projections: diagram presentation and Human Task catalog. It must not expose a generic parsed model, raw moddle object, combined catch-all result, or semantic admission decision. A second parser package is excluded because two independently configured source graphs could disagree about element identity, extensions, or exact-source binding.

The catalog must never be embedded in the Semantic Process IL, checked semantic node, runtime state, Workflow input, Workflow Query, Event History, semantic stable-state observation, or completion command. A missing, mismatched, corrupt, or unknown catalog makes structured completion unavailable in Product 2 and does not change the engine task.

Direct Product 1 clients may continue to submit any value patch admitted by the selected semantic profile. They do not receive Product 2's structured-form guarantee. Product 2 is the authority for its form contract, while the semantic core remains the authority for occurrence identity, value-domain admission, atomic patch merge, continuation, and command outcome.

This creates one deliberate MVP limitation: “Abort writes `resolution = aborted`” is guaranteed by the Product 2 completion route, not by every possible engine client. A model that must enforce that mapping independently of its user interface needs standard BPMN DataOutput and Data Association semantics, or another separately reviewed process-level mapping contract. It must not solve that requirement by importing Zod or form actions into the semantic core.

## Public contracts

### Definition-bound Human Task catalog

The public wire is a strict JSON contract. Zod is its TypeScript decoder and validator, not its serialization authority. A future JSON Schema projection or a richer authoring format must lower into a new compatible or versioned catalog contract rather than expose Zod internals.

```ts
type HumanTaskCatalogV1 = Readonly<{
  schemaVersion: "bpmn-lean-human-task-catalog/v1";
  processId: string;
  semanticProfile: string;
  sourceSha256: string;
  tasks: readonly HumanTaskDefinitionV1[];
}>;

type HumanTaskDefinitionV1 = Readonly<{
  elementId: string;
  description: string;
  worklistPriority: number;
  form: StructuredFormDefinitionV1;
}>;
```

Every list is source-ordered, every identifier is non-empty and unique in its owning collection, every object rejects extra properties, text and collection lengths have explicit encoded-byte ceilings, and the complete canonical catalog has a deployment ceiling. `worklistPriority` is a Product 2 sorting hint from 0 through 100 and defaults to 50; it is not BPMN `taskPriority`, which remains a deferred User Task instance-management concept rather than a model `FormalExpression`. Each structured User Task requires exactly one BPMN Documentation element whose `textFormat` is absent or exactly `text/plain`, whose XML-decoded character data is nonempty and at most 4,096 UTF-8 bytes, and which contains no child element. `description` preserves that decoded character data exactly, including whitespace, without trimming, collapsing, or Unicode normalization.

Catalog bytes use the existing Product 2 canonical JSON primitive: exact UTF-8; object keys ordered by Unicode scalar value; arrays retained in contract order; the established minimal JSON escapes; safe integers rendered in decimal; and no leading, trailing, or insignificant whitespace. The canonical catalog serializer emits only those bytes, and the strict reader decodes the closed catalog then requires byte identity with a fresh serialization before persistence, retry comparison, or browser delivery.

The catalog describes the tasks of the deployed process alone. A task of a called process therefore gets no form and no priority from it, even when both processes use one element ID; where the called process came with a file of its own, it gets them [from that file](BPM-PLATFORM-HUMAN-WORK-SPEC.md). A form on a User Task of another process in the same file refuses the deployment, and the diagnostic names the task and its process. So does a form on a repeated User Task (Multi-Instance): one repetition submits its output data item alone, from which the engine makes the collection (BPMN 2.0.2 §13.3.7), while a form submits at least a field and the resolution, so no person could complete it. The diagnostic names the task and the ways out: a gateway that leads back to the task, or one task for each person.

Product 2 persists the catalog under the already durable `(processId, version, sourceSha256, semanticProfile)` definition identity. The catalog wire carries no Product 2 version number because Product 2 assigns and binds that version after accepted engine deployment and catalog projection. Retrieval rechecks the complete identity before rendering or accepting a form submission. Candidate-group authorization continues to use the engine-published open-task assignment metadata from `CIB-EXT-0011` and is not duplicated into the catalog.

The neutral metadata contract widens without changing the existing arm:

```ts
type UserTaskAssignment = Readonly<{
  candidates: readonly [{ kind: "group"; id: string }];
}>;

type ExistingM3FormMetadata = Readonly<{
  fields: readonly [{ key: string; type: "string" | "boolean" }];
}>;

type UserTaskMetadata =
  | Readonly<{ assignment: UserTaskAssignment }>
  | Readonly<{ assignment: UserTaskAssignment; form: ExistingM3FormMetadata }>;
```

Before the 2026-11-09 profile consolidation, profile admission selected the exact arm: the M3 form-metadata profiles required assignment plus form and M6 required assignment only. The M3 sources now declare `cibseven-2.2.0`, the M6 sources declare `bpmn-2.0.2`, and the kernel reader carries the whole user-task record under either ([`work.ts`](../packages/bpmn-source/src/kernel-reader/work.ts)). An empty metadata object, an extra key and several candidates remain invalid. Since 2027-01-01 Work also carries a form field without an assignment, for a task [whose model names no group](BPM-PLATFORM-HUMAN-WORK-SPEC.md#a-task-for-which-the-model-names-no-group).

### Structured form definition

```ts
type StructuredFormDefinitionV1 = Readonly<{
  schemaVersion: "bpmn-lean-structured-form/v1";
  fields: readonly StructuredFieldV1[];
  actions: readonly ResolutionActionV1[];
  resolutionVariable: string;
}>;

type ResolutionActionV1 = Readonly<{
  id: string;
  label: string;
  intent: "primary" | "neutral" | "destructive";
  resolutionValue: string;
}>;

type StructuredFieldBase<Default> = Readonly<{
  key: string;
  label: string;
  helpText: string | null;
  defaultValue: Default | null;
  visibleForActions: "all" | readonly string[];
  requiredForActions: readonly string[];
}>;

type ChoiceOptionV1 = Readonly<{
  value: string;
  label: string;
}>;

type StructuredFieldV1 =
  | (StructuredFieldBase<string> & Readonly<{ kind: "text"; multiline: boolean; minLength: number; maxLength: number }>)
  | (StructuredFieldBase<boolean> & Readonly<{ kind: "boolean" }>)
  | (StructuredFieldBase<number> & Readonly<{ kind: "integer"; minimum: number; maximum: number }>)
  | (StructuredFieldBase<string> & Readonly<{ kind: "date" }>)
  | (StructuredFieldBase<string> & Readonly<{ kind: "singleChoice"; options: readonly ChoiceOptionV1[] }>)
  | (StructuredFieldBase<readonly string[]> & Readonly<{ kind: "multipleChoice"; options: readonly ChoiceOptionV1[]; maxItems: number }>);
```

`null` in `defaultValue` means no default; M6 does not need a default whose semantic value is null. `visibleForActions: "all"` means visible for every action; otherwise the array is nonempty. `requiredForActions` may be empty. All referenced action IDs must exist, required actions must be visible, field keys must differ from `resolutionVariable`, and action IDs, field keys, option values, and action `resolutionValue` values are unique in their owning collections. The selected M6 field kinds are:

| Kind | Product 2 input and process value | M6 validation |
|---|---|---|
| `text` | String or null | single-line or multiline, Unicode-scalar minimum and maximum |
| `boolean` | Boolean or null | explicit Boolean, never truthy coercion |
| `integer` | safe integer or null | inclusive minimum and maximum, each any safe integer |
| `date` | String or null | exact `YYYY-MM-DD` calendar date, no clock or time zone |
| `singleChoice` | String or null | exact member of an ordered literal option set |
| `multipleChoice` | ordered unique String list or null | exact members, maximum items, canonical declaration order |

One catalog has at most 128 tasks, one form has 1 through 32 fields and 2 through 8 actions, one choice field has 1 through 64 options, and one form has at most 256 total options. A `multipleChoice.maxItems` is at most the lesser of its option count and 32; its default, compatible current value, and submission must satisfy the same membership, uniqueness, and item bound. Identifiers have at most 256 UTF-8 bytes, labels and help text at most 4,096 UTF-8 bytes, and the complete canonical catalog at most 524,288 UTF-8 bytes. A submitted text has at most 8,192 UTF-8 bytes, which is what the engine stores in one text, whatever `maxLength` the field declares, and the complete structured-completion request has a 131,072-byte decoded JSON ceiling, twice what one completion can write. Field-specific minima and maxima must be internally consistent and cannot exceed these outer limits.

M6 allows only literal constraints and action-ID membership. A current compatible Process value wins over a literal default, a default applies only when the key is absent, and nothing is coerced. A current value that does not fit its field costs no action: the field is empty, and beside it stands what is stored, shortened where it is long, and why it does not fit. Left alone, the value stays as it is (`kept`), never null; an entry replaces it; and removing it is an act of its own, the button *Remove the stored value*. An action that requires the field asks for an entry. An Integer outside its `integer` field's range is not incompatible: the form shows it, and a completion that keeps it is refused at that field with `valueOutOfRange`. The JSON contract is intentionally shaped so later Zod schemas can add nested objects, discriminated unions, refinements, and pure transformations in a new version without adding those concepts to BPMN semantics. Richer form input may still compute a flat patch of already admitted process values. Persisting a nested value itself requires a separately reviewed generic process-value extension, but never a form schema in the core. Any later computation that performs I/O, reads ambient time, depends on actor-local state, or produces a nondeterministic result requires a separate Product 2 contract.

### Structured completion request

The existing `PUT /api/v1/work-task-completions/{actionId}` route retains `actionId` in the path. Its strict body becomes a closed union of the existing M3 `submittedValues` shape and this M6 shape:

```ts
type StructuredWorkCompletionRequestV1 = Readonly<{
  schemaVersion: "bpmn-lean-structured-work-completion/v1";
  taskId: PublicWorkTask["task"]["id"];
  expectedClaimGeneration: number;
  resolutionActionId: string;
  fields: Readonly<Record<string, unknown>>;
  /** The form's `valueVersions` as the person saw them. */
  shownVersions?: readonly string[];
}>;
```

The byte-level JSON decoder rejects duplicate object keys before ordinary parsing. The route resolves the exact claimed occurrence and definition version, loads the matching catalog, and passes the body through the catalog-selected Zod schema.

Product 2 computes `submittedValues` as follows:

1. reject an unknown action, unknown or duplicate key, hidden submitted field, missing required visible field, wrong type, failed bound, invalid option, or duplicate list member;
2. normalize each accepted multiple-choice list into catalog option declaration order, so permutations of the same selected set have one durable meaning;
3. emit one binding for every field, because the completion submits the task's whole OutputSet: tagged null for an optional visible blank ([what blank means](#an-emptied-field)), and `kept` for a field hidden for the chosen action (below), for a visible one that was left alone with a value that does not fit it, and for unchanged ones of a completion that would be too long ([below](#a-form-that-shows-more-than-one-completion-can-write));
4. append exactly one String binding from `resolutionVariable` to the chosen action's fixed `resolutionValue` and reject any field key equal to that variable;
5. sort the resulting bindings by the existing canonical binding order and submit them through the existing content-bound completion command.

A field shows the present value of the item that its Data Output is copied to ([task detail](BPM-PLATFORM-HUMAN-WORK-SPEC.md#task-detail-and-typed-form)), and a field hidden for the chosen action leaves that value as it is. The browser never sends a hidden field, and Product 2 sends no value for it either: the engine reads the value and completes the task in one step, so a change that another branch or an operator made after the form was opened stands. Three consequences follow. An item without a value has null afterwards and no longer none, because a completion writes every Data Output and cannot leave one out: `isPresent` and `isNull` of it, both false before, are both true then, and a later form on the item shows it blank and not its default. The write is a write like any other: it stands in the history with the value unchanged. And hiding a field clears nothing: a model in which an action must clear a value says so itself, with a later step that writes null or with an action that shows the field for the person to empty. Since a person may believe that a field they no longer see is given up, the form names under its buttons the fields that each action does not change.

`maxLength` counts characters and may be up to 8,192, while the engine counts as many bytes, so a field takes the shorter of the two (`textFieldRoom`): 8,192 plain letters, 4,096 letters such as ä, and fewer of symbols. The form says at each text field while one types how much still fits, and by how many characters a text is too long; it cuts nothing silently. The server judges by the same function and refuses a longer text as `valueTooLarge` at its field before reservation. A choice submits at most 32 identifiers of at most 256 bytes and no value of a form is nested, so a text is the only value of a form that can pass the engine's bounds in ordinary use. No form can ask for a longer text than the engine stores: the catalog takes no `minLength`, `maxLength`, default or `resolutionValue` above 8,192, and a file that declares one is refused at deployment as `unsupportedHumanTaskCatalog`.

After field and action validation, Product 2 canonicalizes every tagged value, binding, complete patch, and public completion-request candidate before reservation. It rejects a value over 16,384 bytes, a binding over 20,480 bytes, a patch over the room that the engine leaves it, or a request candidate over 131,072 bytes as `formValidationFailed` with the complete-form issue `computedPatchTooLarge`. The room is 65,536 bytes, which the engine takes for the whole command, less the task, the `actionId` and 1,024 bytes for the names around them, so no completion is accepted that the engine then refuses for its size. The issue names in `excessCharacters` how many characters have to go, counted from the end of the longest new text on, and the page tells the person. These Product 2 checks use the exact public tagged request and patch shapes with the Product 2 canonical JSON primitive; they neither compute nor replace Product 1's private content-bound command tuple. The failure is checked server-side before reservation and before any engine-gateway call, while Product 1 independently repeats its canonical tuple and host-envelope checks at its own trust boundary.

Form rejection is a Product 2 request-domain result before engine dispatch. It leaves claim state, task state, Process variables, semantic history, and Work audit unchanged. Product 2 must prove that its engine gateway was not called. Once Product 2 has sent the command, the existing committed, rejected, conflict, infrastructure-failure, exact-retry, reservation, and audit rules remain unchanged.

<a id="a-form-that-shows-more-than-one-completion-can-write"></a>**A form that shows more than one completion can write.** Eight full texts pass that room, and a form can show 31, as many as an instance holds. What a person did not write must not stop them, so where the computed patch would be too long, Product 2 sends `kept` for fields whose stored value is unchanged, the longest first, until it fits, and the engine leaves those values as they are. A field counts as unchanged where its value is stored, fits it and is the one submitted, or where the request leaves it out. A default that the form proposes and nothing stores yet is an entry, since the engine has nothing to keep. A field whose Data Output is copied to several items shows no stored value, so it is never `kept`. A person's own new texts still have to fit one completion together, seven full ones, and the message speaks of those alone.

A field that is submitted counts as unchanged only for a caller that sends `shownVersions`, because only then is it known that the caller saw the stored value. Without them a submitted value is an order to write it, and eight full texts are refused as before; a caller that has read no form leaves out what it does not mean to change.

The page leaves unchanged fields out of a request whose fields pass 65,536 bytes, since the request has a limit too. A field that the action requires may therefore be left out by a caller that sends `shownVersions` where a fitting value other than null is stored; without versions, or where the form showed a default or nothing, it stays missing.

Existing retained-action precedence also remains unchanged. For an already known `actionId`, Product 2 first checks the bound actor, task, claim generation, retained catalog identity, and canonical structured request without requiring the task still to be open. A request that names the same fields, in whatever order, and computes the same canonical patch, a multiple-choice permutation included, recovers the retained result; a changed action, field value, task, generation, or catalog binding conflicts. So does a request that names other fields, even when they resolve to the same values: the patch has an entry for every field of the form, so the retained action also keeps the names of the submitted ones. What a field held that was `kept` is not stored; the action keeps the versions of the values that the form showed, where the request named them, so it can be told later whether a given text is the one that was approved. Its repeat has to leave the field out as the first request did, or submit the value that its own `shownVersions` names, whatever is stored by now; any other value conflicts. Which fields an action stored before 2026-12-27 named is not known: migration 0027 and the local store name every value it holds, the resolution variable included, so any repeat of such an action is refused as different, while recovery, which compares no request, still finishes an open one. An action stored before 2026-12-30 holds null for a field hidden for its action: its repeat is refused as different too, and recovery sends that null. Only an unseen action performs a fresh task read, the comparison with what was shown, validation, canonicalization, reservation, and engine dispatch.

The public error is `formValidationFailed` with an ordered non-empty list of field or action issues. Each issue contains a stable code and either one field key, the action selector, or the complete form. It contains no Zod issue object, regex implementation, source XML, stack, host identity, or submitted secret value.

#### A field that only another action shows

The form opens with the fields of its first action. A press of another action brings its fields into sight; as long as one of them was never shown, that press submits nothing, names the new fields and asks for the same action again. Otherwise an optional comment could not be given, and a proposed value would be stored without anybody having seen it.

#### An emptied field

A field that the action does not require is blank again when a person erases what is in it, and it then submits null, as if nothing had been entered. Two values are not blank: an empty choice of several, and an empty text in a field whose `minLength` is 0; each is submitted as itself where the form opened with a value in the field, and as null where it opened blank. A stored value that does not fit its field stays when the entry over it is erased, and goes only by "Remove the stored value". In a field that the action requires, an erased entry is refused at the field. Characters that are no number or no complete date are refused as well: the browser reports such a field as empty, so the page asks it whether something unreadable is in it and never takes that for a blank.

#### A value changed while the form was open

A visible field is different, since the person answers for what is shown: keeping a value of 5,000 for someone who approved the 500 they saw would be as wrong as overwriting it. The request therefore names the versions of the values the form showed ([task detail](BPM-PLATFORM-HUMAN-WORK-SPEC.md#task-detail-and-typed-form)), and Product 2 compares them with a fresh reading before it validates or reserves anything. Where a field that the action shows has another value by now, nothing is completed: the answer is `formValidationFailed` with `currentValueChanged` for each such field. The page reads the task again and shows at the field what was shown at opening and what is stored now. The person confirms by submitting again, or changes the entry first. The form says so under its buttons before anything happens: "If something this action asks you to decide on or replace has changed, we show you before you proceed."

- An untouched field then shows the new value, and submitting again confirms it.
- An entered value stays in its field, and the page names the choice by both values: "Submitting replaces 5,000 with 600." beside the button "Keep 5,000", which gives the entry up. Where one of the two is longer than 60 characters it says "Submitting replaces what is stored now with your entry.", because two long texts may differ only where a sentence would cut them. It is stopped as well, because the person decided to replace the value they saw and not the later one; without the stop the other person's change would be lost just as silently.
- A field that the action hides stops nothing, since its value is kept.
- The page reads a task again by itself too, for example when its window comes back to the front. A change found that way is told at the field at once, and the next submission is still stopped once, so that nobody confirms a value that changed under their hand.
- Each further change stops once more: whoever was told of 5,000 and submits while 6,000 is stored is told of 6,000 first. A value that is back at what it was when the form was opened stops nobody; the note then names the value in between.
- Two different values never read alike without a reason. Long texts are shown from shortly before their first difference, two choices with one label by their own values, and where texts differ only in spaces, line breaks or characters that look alike, the note says so.
- Where the form can show neither value, a second press is no comparison, so it stops until the person chooses at the field: keep what is stored now, remove it, or replace it by an entry. Each button says what it does.
- A proposed value (`defaultValue`) and the same value stored are one version, so whoever stores what the form proposes anyway stops nobody. A request that names versions and leaves out a required field with a proposed value that nothing stores is answered `currentValueChanged` and not `requiredFieldMissing`: the page left the field out because its value was stored, so it has been removed since. The page then reads the task again and submits the proposed value itself. Any other caller has to name the value.
- A first submission without an answer is repeated by *Retry completion*. If its repeat is stopped for a changed value, the page releases the action and shows the change with the entries kept ([completion](BPM-PLATFORM-HUMAN-WORK-SPEC.md#user-interface-and-selected-stack)).
- A repeat and a recovery of an action that Product 2 has accepted are never compared, since its own earlier write would stop them.
- A caller that sends no versions is not compared, and a visible field it leaves out gets the value read when the completion arrives, or is `kept` where the completion would be too long.

One window remains: the time between that reading and the step in which the engine takes the completion. In it the later write still wins, and nobody is told; for a field that is `kept` because the completion would be too long, the later write is the other one, so it stays and the person has approved the value before it. No page tells that afterwards; the versions kept with the action show it to whoever compares them in the database. An item that is removed in the window has no value afterwards, also where the action requires the field. It normally lasts as long as one reservation in the database and one call of the engine, so it matters when two people submit in the same moment. It lasts longer for an action that was accepted while the engine did not answer: a retry or the recovery after a restart sends it when the engine is back, with what the person approved before. Only the engine can close it, by comparing expected values in the completion's own step as it already reads a `kept` one there. That needs a value form beside `kept` in the host's completion, a refusal of its own through the engine's contract, the comparison with the shown versions that the accepted action already keeps, and the page's answer to that refusal; the kernel and Lean stay as they are. The estimate is one to one and a half agent-days, unmeasured.

## BPMN 2.0.2 boundary

BPMN 2.0.2 Clause 10.3.4.1 and Table 10.13 define a User Task as human work managed by a task manager and give it an optional list of Rendering extension hooks. The standard deliberately leaves Rendering content undefined and states that a User Task can be deployed even when an implementation does not support its rendering methods. Clause 13.3.3 requires activation to distribute the User Task to its assigned person or group and completion after the work has been done. Potential Owner, actual owner, and the Table 10.14 `taskPriority` User Task instance attribute are standard Human Task concepts, but their complete identity, assignment, and instance-management semantics are not implemented by this specification.

BPMN's Activity data account separately defines InputOutputSpecification, InputSet, OutputSet, DataInput, DataOutput, and Data Associations, and states that User Tasks have access to those data-aware elements. The form does not define those elements: a structured User Task declares them in standard BPMN, one Data Output whose id is each field key and one whose id is `resolutionVariable`, all in its one OutputSet, because under `bpmn-2.0.2` a completion submits exactly the OutputSet and names each Data Output by id ([data semantics](kernel/semantics/DATA-SEMANTICS-SPEC.md)). The form is a Product 2 view onto that declared output contract. [The BPMN requirement ledger](BPMN-REQUIREMENT-LEDGER.md#reviewed-requirements) therefore keeps the standard Potential Owner and full data mechanisms unsupported. M6 targets the structural `BPMN-UTASK-RENDERING-01` requirement by admitting the Rendering hook while keeping its project-defined contents outside execution semantics.

CIB Seven forms are research input only. M6 neither widens `CIB-EXT-0012`, adds a new CIB form relationship, nor admits CIB `formData`, form-field validators, form references, buttons, or `camunda:priority` into the selected semantic profile. The `bpmn-2.0.2` profile lists the independently classified `CIB-EXT-0011` literal candidate-group attribute and no form relationship. The neutral passive `UserTaskMetadata` wire therefore becomes a closed union of the existing assignment-plus-form shape and a new assignment-only shape, without changing any existing artifact bytes. The M3 CIB form-metadata sources, now declared under `cibseven-2.2.0`, and their passive observations remain unchanged.

## Selected rules

### Catalog and form rules

- `SHW-BPMN-01`: User Task activation, exact-occurrence completion, and outgoing control retain the existing BPMN lifecycle account; a rendering or Product 2 validation result never becomes a semantic transition.
- `SHW-RENDER-01`: zero or more BPMN Rendering hooks remain legal semantic source; one exact project rendering kind may produce a catalog, while absent, unknown, or unsupported renderings do not change the executable checked graph or program.
- `SHW-ASSIGN-01`: an M6 source, declared under `bpmn-2.0.2`, admits exactly one nonempty literal candidate group through existing `CIB-EXT-0011`, publishes the neutral assignment-only metadata shape, and admits no CIB form metadata; authorization and claiming remain Product 2 policy.
- `SHW-CATALOG-01`: an accepted M6 Product 2 definition, one whose source carries the project rendering, produces exactly one canonical catalog bound to its source digest, semantic profile, Process ID, and distinct User Task element IDs. Since the profile became the `bpmn-2.0.2` standards profile, a source without that rendering deploys under it with no catalog, and an invalid rendering is still refused.
- `SHW-CATALOG-02`: Product 2 renders or validates only a catalog whose complete definition identity equals the selected deployed version; absence or mismatch fails closed without engine work.
- `SHW-CATALOG-03`: a structured form's submitted names, its field keys and `resolutionVariable`, equal the Data Output ids of its User Task's one OutputSet; otherwise catalog projection refuses the deployment with `outputContract`, since no completion the form computes could be admitted.
- `SHW-CATALOG-04`: a field that an action hides has one item of its own: exactly one Data Output Association copies its Data Output, and no other output of the task is copied to that item. Otherwise the deployment is refused with the task, the field and the way out, since no single value would leave every item as it is. An association with a transformation, an assignment or several sources is refused by the engine for every task (`mapping.expression`, `data.associationSources` or the reader's own refusal), so none reaches this rule.
- `SHW-CATALOG-05`: a structured form stands on a User Task that is not repeated; otherwise the deployment is refused with the task, the reason and the way out.
- `SHW-CATALOG-06`: a field's value goes somewhere, and so does the chosen action. Of several outputs of a User Task into one item the last one stays, so a value is lost where each item its Data Output is copied to is written again by a later output of the task. The deployment is refused where that happens to a field, also one that some action hides, or to `resolutionVariable`, with the task, the field, what writes the item and the way out: an item of its own, or, beside an output parameter, to remove the parameter or let it write another item. An output parameter counts as a later output, because it can only write a fixed text, null or the value of one name: the engine refuses a computed one under `bpmn-2.0.2` (`mapping.expression`, and `mapping.structuredParameter` for a list, a map or a script). Once a parameter can compute from the entry, a refusal is no longer certain to be right beside one, and the rule may be loosened there. A parameter that reads a name which is no Data Output of the task is refused too, with the parameter and the name: the form gives values for the Data Outputs alone (`SHW-CATALOG-03`), and the engine takes no completion without that one. For a task without a structured form this is the notice `platform.entryNotDeclared`, since another program can send the value. A field that some action hides keeps to `SHW-CATALOG-04` as well. A version that the platform lost comes back under its number all the same, since its instances run already, with the notice `platform.entryNotKept` or `platform.entryNotDeclared` ([tasks without a form](BPM-PLATFORM-HUMAN-WORK-SPEC.md#tasks-without-a-form)), and a version stored before this rule stays as it is. A Data Output that nothing copies never comes this far: the engine refuses it for every task (`data.ioUnassociated`).
- `SHW-FORM-01`: Product 2 owns strict form decoding, field validation, action validation, and completion-patch computation through the versioned JSON contract and its Zod implementation.
- `SHW-FORM-02`: action-dependent behavior is limited to equality with the submitted action ID; hidden fields reject when submitted and keep their item's value, and required visible fields reject when absent or null. A model cannot name another source for what a field shows, such as a Data Input's snapshot.
- `SHW-FORM-03`: list selections are sets at the UI boundary but become ordered unique string lists in catalog option order before command identity is computed.
- `SHW-FORM-04`: a completion that names what its form showed is refused with `currentValueChanged` where a field that the action shows has another stored value by then, whether or not the field was touched; accepted actions are not compared again.
- `SHW-ACTION-01`: one selected action contributes exactly one fixed String resolution binding to the same atomic completion patch; no action is a BPMN transition.
- `SHW-VALIDATE-01`: a Product 2 form rejection performs no semantic dispatch and changes no claim, task, Process, semantic-history, or Work-audit state.

### Generic semantic-data rules

The generic value wire adds exactly these two tagged alternatives to the existing Boolean, String, and null union:

```ts
type M6VariableValue =
  | Readonly<{ kind: "integer"; value: number }>
  | Readonly<{ kind: "stringList"; value: readonly string[] }>;
```

An `integer` decoder requires `Number.isSafeInteger(value)` and rejection of negative zero; the form's author sets an `integer` field's range anywhere in the same domain, so only a form whose `minimum` is below zero takes a negative value. A `stringList` decoder requires a JSON array of well-formed Unicode-scalar strings, at most 32 members, at most 8,192 UTF-8 bytes per member, and at most 16,384 canonical UTF-8 bytes for the complete tagged value. These are generic transport and state bounds, not form option or uniqueness rules. One binding has a 20,480-byte canonical ceiling, one completion patch a 65,536-byte ceiling, and one content-bound command a 131,072-byte ceiling before Temporal dispatch.

- `SHW-DATA-01`: a safe integer is an ordinary immutable Process-variable value in the inclusive range `-9007199254740991` through `9007199254740991`; no coercion, decimal, infinity, NaN, or negative-zero representation is admitted.
- `SHW-DATA-02`: a string list is an ordinary immutable Process-variable value containing source-significant ordered, well-formed strings; generic semantic equality preserves order and multiplicity, including repeated members.
- `SHW-DATA-03`: before the 2026-11-09 consolidation the M6 profile admitted safe integers and string lists only in User Task completion patches, while the existing profiles, Process Start, effect results, mapping expressions, and condition evaluation stayed closed to the new kinds; the consolidated profiles allow the whole portable domain at every surface ([admission](kernel/semantics/ADMISSION-SEMANTICS-SPEC.md#interpretation)).
- `SHW-DATA-04`: accepted bindings use the existing atomic create-or-replace merge and unrelated-binding preservation rules. Rejected wire, profile, or occurrence admission preserves the complete stable state.

Product 2's multiple-choice canonicalization is deliberately separate from `SHW-DATA-02`: semantic string lists are ordered multisets, `["a", "b"]` differs from `["b", "a"]`, and `["a", "a"]` preserves two members. Only a form definition can reject duplicate selections, treat a valid selection as a set, and select catalog order.

## Source admission and rendering projection

The semantic compiler generically admits and preserves bounded standard `bpmn:rendering` content as execution-neutral source. Product 1 does not branch on the project QName, validate the project element's attributes, children, or character-data shape, parse the JSON vocabulary, or emit a catalog. Generic XML well-formedness, parser-warning refusal outside the proved opaque Rendering boundary, and the existing complete-source size ceiling remain Product 1 responsibilities. Product 2 replaces the current DI-only presentation foundation with the single definition-source projection boundary selected above, which alone recognizes the exact project element `bpmnLean:structuredForm` under that Rendering element's inherited `bpmn:extensionElements` hook and validates its placement, absence of extension attributes or child elements, and character data. Its catalog entry point emits only a validated catalog plus closed provenance and never exports raw moddle objects. Unsupported Rendering content never changes the Product 1 checked graph or Semantic Process program.

The extension element contains one strict JSON document as character data and no child element or extension attribute. XML decoding happens first; the resulting text must be strict JSON with no duplicate keys and must decode to this closed source shape:

```ts
type StructuredHumanWorkSourceV1 = Readonly<{
  schemaVersion: "bpmn-lean-structured-human-work-source/v1";
  worklistPriority: number;
  form: StructuredFormDefinitionV1;
}>;
```

For example:

```xml
<bpmn:userTask id="ReviewException" name="Review exception" xmlns:bpmnLean="urn:bpmn-lean:bpmn:extensions:v1">
  <bpmn:documentation>Review the expense exception and choose a resolution.</bpmn:documentation>
  <bpmn:ioSpecification id="ReviewExceptionIoSpecification">
    <bpmn:dataOutput id="confirmed"/>
    <bpmn:dataOutput id="resolution"/>
    <bpmn:inputSet id="ReviewExceptionInputSet"/>
    <bpmn:outputSet id="ReviewExceptionOutputSet">
      <bpmn:dataOutputRefs>confirmed</bpmn:dataOutputRefs>
      <bpmn:dataOutputRefs>resolution</bpmn:dataOutputRefs>
    </bpmn:outputSet>
  </bpmn:ioSpecification>
  <bpmn:rendering id="ReviewExceptionRendering">
    <bpmn:extensionElements>
      <bpmnLean:structuredForm>{"schemaVersion":"bpmn-lean-structured-human-work-source/v1","worklistPriority":80,"form":{"schemaVersion":"bpmn-lean-structured-form/v1","fields":[{"key":"confirmed","label":"Confirm review","helpText":null,"defaultValue":null,"visibleForActions":"all","requiredForActions":["approve","abort"],"kind":"boolean"}],"actions":[{"id":"approve","label":"Approve","intent":"primary","resolutionValue":"approved"},{"id":"abort","label":"Abort","intent":"destructive","resolutionValue":"aborted"}],"resolutionVariable":"resolution"}}</bpmnLean:structuredForm>
    </bpmn:extensionElements>
  </bpmn:rendering>
</bpmn:userTask>
```

Leading and trailing JSON whitespace is accepted, then discarded by strict decoding and canonical projection. XML comments, processing instructions, mixed child content, multiple project form elements, and non-project Rendering content are either ignored as unsupported Rendering for ordinary engine execution or rejected by the M6 Product 2 catalog route, never reinterpreted as BPMN behavior.

The project namespace `urn:bpmn-lean:bpmn:extensions:v1` owns the complete M6 field, option, constraint, action, condition, help-text, and static Product 2 worklist-priority vocabulary. Standard BPMN Documentation supplies task description. The project extension must not add elements to the CIB namespace, impersonate standard DataInput or DataOutput semantics, or accept unknown descendant content. The Product 2 adapter's registered moddle descriptor and exact projection-key inventory remain boundaries for the catalog projector, not Product 1 semantic-node capabilities.

Catalog failure is reported separately from BPMN semantic admission. Product 1 may return an admitted definition whose exact source has no Product 2-supported rendering. Product 2's M6 deployment service runs catalog projection only after engine acceptance, requires exactly one valid structured Human Task catalog for its selected model, and can refuse the product deployment with typed Product 2 diagnostics without describing the BPMN Process as semantically unsupported.

## Retained model and user journeys

The project-owned `expense-exception-review` model is `None Start Event -> Review exception User Task -> Exclusive Gateway -> three distinct None End Events`. Its task catalog contains:

| Key | Kind | Purpose |
|---|---|---|
| `requestReference` | Text | required external reference |
| `expenseDate` | Date | required calendar date |
| `approvedAmount` | Integer | optional bounded amount |
| `costCenter` | Single choice | required static accounting choice |
| `riskFlags` | Multiple choice | bounded flat array |
| `notifySubmitter` | Boolean | explicit communication decision |
| `resolutionReason` | multiline Text | visible and required for Request changes and Abort |

The actions are Approve, Request changes, and Abort. They write `resolution = "approved"`, `"changes-requested"`, or `"aborted"`. Existing Simple Boolean String equality routes the first two values and uses the default path for Abort. The gateway does not inspect form structure.

Retained answer-free scenarios cover all three actions. Product 1 evidence proves generic value transport, atomic patching, routing, Worker replacement, exact retry, conflicting-payload refusal, history, and replay. Product 2 browser journeys prove deployment and catalog binding, priority ordering, claim, accessible controls, all field types, action-dependent reason input, client and server rejection, no engine call on invalid data, canonical list retry, changed-action conflict, terminal status, semantic history, and the exact Work audit chain.

The model enters the executable corpus as journey-backed and must cover every currently supported M6 field kind. A source mutation that swaps an action binding, a catalog mutation that changes an element ID or source digest, a hidden-field submission, a duplicate list member, an option-order permutation, an unsafe integer, and a same-command changed action are required separators.

## Lean and semantic-core assurance lane

Lean and the independent TypeScript semantic core own `SHW-DATA-01` through `SHW-DATA-04` plus the passive assignment shape in `SHW-ASSIGN-01`. They add safe-integer and string-list values, exact wire decoding, profile admission, equality, atomic replacement, old-profile refusal, state-preserving rejection, and exact preservation of the existing candidate-group projection without a form block. They add no new form, field, option, action, requiredness, visibility, Zod, description, priority, or catalog type.

The Lean lane is **proved** for the generic data increment and assignment-only metadata composition. Required theorems cover safe-integer bounds, string-list equality, order and multiplicity preservation, accepted atomic merge and unrelated-key preservation, old-profile and wrong-surface refusal, complete state preservation for invalid values, exact assignment preservation, and absence of a form block. The nearest checked non-law is that reordered semantic lists commute or compare equal; they do not.

No new semantic transition family is introduced. Existing User Task completion and internal Exclusive Gateway closure are reused unchanged.

## Temporal hosting and refinement preflight

Durable ingress remains the existing content-bound Workflow Update. The Workflow receives only the computed canonical `submittedValues` patch and never receives the form catalog or raw browser submission. Active User Task waits, occurrence identity, command-result recovery, conflicting-payload refusal, Worker replacement, terminal handling, publication, and replay remain the existing mechanisms.

Safe integers and string lists must survive Update encoding, Workflow state, Query results, receipts, canonical history export, replay, and duplicate comparison without host coercion or array mutation. Product 1 independently enforces the same value, binding, patch, and command ceilings before Temporal transport. Product 2's pre-reservation check does not replace that host-boundary admission.

The smallest refinement witness accepts one canonical mixed-type patch containing a repeated generic list member, replaces the Worker before completion, recovers an identical retry, rejects the same command ID with reordered semantic list data, and reaches the branch selected by the resolution String. A Product 2 witness separately proves that multiple-choice duplicates reject while UI permutations canonicalize before command identity and therefore recover the same result.

No Activity, Signal, Timer, Child Workflow, Search Attribute, cancellation mechanism, Workflow-side schema validator, external form fetch, or new Task Queue is required.

## Evidence matrix

| Claim | Required independent evidence |
|---|---|
| Catalog source and binding | exact-source positive fixture; canonical byte oracle; Documentation text-format, child-content, and whitespace separators; unknown key, duplicate ID, wrong digest, wrong element ID, unknown extension, and ordering mutations |
| BPMN and assignment boundary | exact standard User Task lifecycle regression; rendering-present versus rendering-absent executable-program equality; unsupported-rendering deployment control; exact `CIB-EXT-0011` assignment-only projection; CIB formData refusal; full data-family remains rejected rather than silently approximated |
| Generic values and merge | descriptive Lean theorems, independently authored TypeScript tests, strict schema/canonical-JSON mutations for negative-zero, unsafe, reordered, repeated, and oversized values, and old-profile refusal |
| Product 2 validation and computation | Zod contract tests, independent server tests proving zero engine calls on rejection, action/list and every value/binding/patch/command ceiling mutation, and public-error privacy |
| Temporal refinement | exact mixed-value live Workflow witness, Worker replacement, duplicate and conflict recovery, history, replay, and payload ceilings |
| Product journey | 1280 and 1600 Chromium paths for all actions, dynamic reason input, keyboard behavior, validation focus, History, and Work audit |
| Corpus coverage | retained model registration, exact capability accounting, generated corpus map, and production-backed journey |

BPMN, Lean, TypeScript, Temporal, and Product 2 evidence have different denominators. A green form journey is not BPMN conformance evidence, CIB form behavior is not proof of project action semantics, and Zod validation is not a semantic-core theorem.

## Reopen conditions

One authoritative Product 2 Zod schema factory per catalog version, server-authoritative execution, client-safe descriptions, and mutation tests at every boundary keep form rules out of BPMN import and the semantic core. Catalog-order canonicalization remains distinct from generic semantic list order and multiplicity.

Reopen this specification before adding nested objects or heterogeneous arrays to an admitted semantic value, arbitrary field-to-field or scripted computation, I/O during form computation, Workflow-side form validation, a mutable or remotely resolved catalog, `latest` binding, draft state, attachments, timers, multiple assignment identities, a new completion command family, form facts in semantic observations, standard DataInput/DataOutput execution, or a CIB form construct.

## Independent cold-review receipt

| Stage | Review target | Isolation | Verdict | Correction audit |
|---|---|---|---|---|
| Proposal | `d116ece` | `fork-turns-none` | `approve-with-required-edits` | `da96485` |
| Semantic checkpoint | `c40943b` | `fork-turns-none` | `approve-with-required-edits` | `9527072` |
| Closure | `c1ee125` | `fork-turns-none` | `approve-with-required-edits` | `7c35fd1` |

The proposal stage used two correction rounds. The first corrected value-domain compatibility, jointly satisfiable ceilings, the Product 1 and Product 2 Rendering boundary, catalog canonicalization, BPMN Documentation projection, `taskPriority` classification, and the owner inventory. The second added the published engine Work API and its focused gateway guards to that inventory; the same reviewer approved the final target with no remaining finding. Closure used one correction round to close complete-form validation ordering, dynamic-key decoding, and the default Work bundle measurement.
