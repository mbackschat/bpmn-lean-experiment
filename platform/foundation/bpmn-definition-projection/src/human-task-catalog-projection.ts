import { createHash } from "node:crypto";

import {
  decodeCanonicalHumanTaskCatalogV1,
  decodeStructuredFormDefinitionV1,
  parseWireJson,
  serializeHumanTaskCatalogV1,
  structuredFormSignedPositions,
} from "@bpmn-lean/platform-contracts";
import type {
  HumanTaskCatalogV1,
  HumanTaskDefinitionV1,
  StructuredFormDefinitionV1,
} from "@bpmn-lean/platform-contracts";

import {
  findProcess,
  parsePresentationModel,
} from "./presentation-model.js";
import type { ModdleElement } from "./presentation-model.js";
import { sourceReferences } from "./layout-inventory.js";
import { hasChildlessCatalogTextContainers } from "./catalog-xml-shape.js";

// guard-exception(7): PLAN P1: the platform selects the human-work catalog by profile identity until the catalog property lands
const structuredHumanWorkProfile = "bpmn-2.0.2";
const structuredFormSourceVersion =
  "bpmn-lean-structured-human-work-source/v1";
const maximumSourceBytes = 1_048_576;
const maximumIdentityBytes = 256;
const lowercaseSha256 = /^[0-9a-f]{64}$/u;

export type HumanTaskCatalogProjectionBinding = Readonly<{
  processId: string;
  semanticProfile: string;
  sourceSha256: string;
}>;

export type HumanTaskCatalogProjectionProvenance = Readonly<{
  kind: "exactBpmnSource";
  processId: string;
  semanticProfile: string;
  sourceSha256: string;
}>;

export const HumanTaskCatalogProjectionInvalidEvidence = {
  SourceBinding: "sourceBinding",
  SourceDocument: "sourceDocument",
  ProcessSelection: "processSelection",
  UserTaskIdentity: "userTaskIdentity",
  RenderingPlacement: "renderingPlacement",
  Documentation: "documentation",
  CatalogContract: "catalogContract",
  OutputContract: "outputContract",
} as const;

export type HumanTaskCatalogProjectionInvalidEvidence =
  typeof HumanTaskCatalogProjectionInvalidEvidence[
    keyof typeof HumanTaskCatalogProjectionInvalidEvidence
  ];

export type HumanTaskCatalogProjectionResult =
  | Readonly<{
      kind: "catalog";
      catalog: HumanTaskCatalogV1;
      provenance: HumanTaskCatalogProjectionProvenance;
    }>
  | Readonly<{ kind: "absent" }>
  | Readonly<{
      kind: "invalid";
      evidence: HumanTaskCatalogProjectionInvalidEvidence;
    }>
  /** A User Task of another process of the file has a form; the catalog describes the bound process's tasks alone. */
  | Readonly<{ kind: "formInOtherProcess"; processId: string; elementId: string }>
  /** An action hides `field`, but no item is the field's alone, so its value cannot be kept (`keepsItsItem`). */
  | HiddenFieldWithoutItem
  /** A repeated User Task has a form, which no repetition could complete (`projectUserTask`). */
  | FormOnRepeatedTask;

type HiddenFieldWithoutItem = Readonly<{ kind: "hiddenFieldWithoutItem"; elementId: string; field: string }>;
type FormOnRepeatedTask = Readonly<{ kind: "formOnRepeatedTask"; elementId: string }>;

/**
 * Projects the M6 Product 2 catalog from the same private parser graph used for DI.
 * The result has no semantic-admission authority and never exposes a moddle value.
 */
export async function projectHumanTaskCatalog(
  sourceXml: string,
  binding: HumanTaskCatalogProjectionBinding,
): Promise<HumanTaskCatalogProjectionResult> {
  if (!validSourceBinding(sourceXml, binding)) {
    return invalid(HumanTaskCatalogProjectionInvalidEvidence.SourceBinding);
  }
  if (!hasChildlessCatalogTextContainers(sourceXml)) {
    return invalid(HumanTaskCatalogProjectionInvalidEvidence.SourceDocument);
  }

  let definitions: ModdleElement;
  try {
    const parsed = await parsePresentationModel(sourceXml, "BPMN catalog source");
    definitions = parsed.definitions;
  } catch {
    return invalid(HumanTaskCatalogProjectionInvalidEvidence.SourceDocument);
  }
  let process: ModdleElement;
  try {
    process = findProcess(definitions, binding.processId);
  } catch {
    return invalid(HumanTaskCatalogProjectionInvalidEvidence.ProcessSelection);
  }
  if (process.id !== binding.processId) {
    return invalid(HumanTaskCatalogProjectionInvalidEvidence.ProcessSelection);
  }

  const userTasks = (process.flowElements ?? []).filter(
    (element) => element.$type === "bpmn:UserTask",
  );
  const taskIds = userTasks.map(({ id }) => id);
  if (
    taskIds.some((id) => !validIdentity(id)) ||
    new Set(taskIds).size !== taskIds.length
  ) {
    return invalid(HumanTaskCatalogProjectionInvalidEvidence.UserTaskIdentity);
  }

  const allProjectForms = collectProjectForms(definitions);
  const recognizedProjectForms = new Set<ModdleElement>();
  const tasks: HumanTaskDefinitionV1[] = [];
  for (const userTask of userTasks) {
    const result = projectUserTask(userTask, recognizedProjectForms);
    switch (result.kind) {
      case "absent":
        break;
      case "invalid":
        return invalid(result.evidence);
      case "hiddenFieldWithoutItem":
      case "formOnRepeatedTask":
        return result;
      case "task":
        tasks.push(result.task);
        break;
    }
  }

  if (
    allProjectForms.size !== recognizedProjectForms.size ||
    [...allProjectForms].some((form) => !recognizedProjectForms.has(form))
  ) {
    return formInOtherProcess(definitions, process) ?? invalid(HumanTaskCatalogProjectionInvalidEvidence.RenderingPlacement);
  }
  if (tasks.length === 0) return Object.freeze({ kind: "absent" });

  try {
    const canonical = serializeHumanTaskCatalogV1({
      schemaVersion: "bpmn-lean-human-task-catalog/v1",
      processId: binding.processId,
      semanticProfile: binding.semanticProfile,
      sourceSha256: binding.sourceSha256,
      tasks,
    });
    const catalog = decodeCanonicalHumanTaskCatalogV1(canonical);
    const provenance = Object.freeze({
      kind: "exactBpmnSource" as const,
      processId: catalog.processId,
      semanticProfile: catalog.semanticProfile,
      sourceSha256: catalog.sourceSha256,
    });
    return Object.freeze({ kind: "catalog", catalog, provenance });
  } catch {
    return invalid(HumanTaskCatalogProjectionInvalidEvidence.CatalogContract);
  }
}

type FormInOtherProcess = Extract<HumanTaskCatalogProjectionResult, Readonly<{ kind: "formInOtherProcess" }>>;

function formInOtherProcess(definitions: ModdleElement, selected: ModdleElement): FormInOtherProcess | null {
  for (const other of definitions.rootElements ?? []) {
    if (other.$type !== "bpmn:Process" || other === selected) continue;
    const task = userTasksIn(other).find((userTask) => structuredForms(userTask).length > 0);
    if (validIdentity(other.id) && validIdentity(task?.id)) {
      return Object.freeze({ kind: "formInOtherProcess", processId: other.id, elementId: task.id });
    }
  }
  return null;
}

function userTasksIn(container: ModdleElement): readonly ModdleElement[] {
  return (container.flowElements ?? []).flatMap((element) =>
    element.$type === "bpmn:UserTask" ? [element] : userTasksIn(element));
}

function structuredForms(userTask: ModdleElement) {
  return (userTask.renderings ?? []).flatMap((rendering) =>
    (rendering.extensionElements?.values ?? [])
      .filter((value) => value.$type === "bpmnLean:StructuredForm")
      .map((form) => ({ rendering, form })));
}

type UserTaskProjection =
  | Readonly<{ kind: "absent" }>
  | Readonly<{
      kind: "invalid";
      evidence: HumanTaskCatalogProjectionInvalidEvidence;
    }>
  | HiddenFieldWithoutItem
  | FormOnRepeatedTask
  | Readonly<{ kind: "task"; task: HumanTaskDefinitionV1 }>;

function projectUserTask(
  userTask: ModdleElement,
  recognizedProjectForms: Set<ModdleElement>,
): UserTaskProjection {
  if (!validIdentity(userTask.id)) {
    return invalid(HumanTaskCatalogProjectionInvalidEvidence.UserTaskIdentity);
  }
  const carriers = structuredForms(userTask);
  if (carriers.length === 0) return Object.freeze({ kind: "absent" });
  if (carriers.length !== 1 || userTask.renderings?.length !== 1) {
    return invalid(HumanTaskCatalogProjectionInvalidEvidence.RenderingPlacement);
  }

  const carrier = carriers[0];
  if (carrier === undefined || !hasExactCarrierShape(carrier.rendering, carrier.form)) {
    return invalid(HumanTaskCatalogProjectionInvalidEvidence.RenderingPlacement);
  }
  recognizedProjectForms.add(carrier.form);

  const description = projectDescription(userTask);
  if (description === undefined) {
    return invalid(HumanTaskCatalogProjectionInvalidEvidence.Documentation);
  }
  const source = decodeStructuredFormSource(carrier.form.body);
  if (source === undefined) {
    return invalid(HumanTaskCatalogProjectionInvalidEvidence.CatalogContract);
  }
  // One repetition submits its output data item alone (docs/kernel/semantics/MULTI-INSTANCE-SEMANTICS-SPEC.md,
  // `undeclared-output`), and a form submits two names at least: a field and the resolution.
  if (userTask.loopCharacteristics !== undefined) return Object.freeze({ kind: "formOnRepeatedTask", elementId: userTask.id });
  if (!submitsExactOutputSet(userTask, source.form)) {
    return invalid(HumanTaskCatalogProjectionInvalidEvidence.OutputContract);
  }
  const { fields, actions } = source.form;
  const unkept = fields.find((field) => actions.some(({ id }) => field.visibleForActions !== "all" && !field.visibleForActions.includes(id)) &&
    !keepsItsItem(userTask, field.key));
  if (unkept !== undefined) return Object.freeze({ kind: "hiddenFieldWithoutItem", elementId: userTask.id, field: unkept.key });
  return Object.freeze({
    kind: "task",
    task: Object.freeze({
      elementId: userTask.id,
      description,
      worklistPriority: source.worklistPriority,
      form: source.form,
    }),
  });
}

/**
 * Whether the form submits exactly the User Task's OutputSet: under `bpmn-2.0.2` a completion must name every Data
 * Output of its one OutputSet by id and nothing else (docs/kernel/semantics/DATA-SEMANTICS-SPEC.md, `undeclared-output`
 * and `output-unavailable`), so a form submitting any other name set could never complete its task.
 */
function submitsExactOutputSet(
  userTask: ModdleElement,
  form: StructuredFormDefinitionV1,
): boolean {
  const outputSets = userTask.ioSpecification?.outputSets ?? [];
  if (outputSets.length > 1) return false;
  const outputIds = (outputSets[0]?.dataOutputRefs ?? []).map(({ id }) => id);
  if (!outputIds.every(validIdentity)) return false;
  const submitted = [...form.fields.map(({ key }) => key), form.resolutionVariable].toSorted();
  return sameKeys(outputIds.toSorted(), submitted);
}

/**
 * Whether the Data Output `outputId` is copied to one item that no other output of the task is copied to. Completing the
 * task writes that item also where the field is hidden, with the value it has already: with two items no one value keeps
 * both, and in an item that a second output writes as well the kept value could replace the one just entered. An
 * association that transforms or assigns never comes this far, since the engine refuses it.
 */
function keepsItsItem(userTask: ModdleElement, outputId: string): boolean {
  const copies = (userTask.dataOutputAssociations ?? []).map((association) => ({
    outputs: sourceReferences(association).map(({ id }) => id), item: association.targetRef?.dataObjectRef ?? association.targetRef,
  }));
  const [own, ...more] = copies.filter(({ outputs }) => outputs.includes(outputId));
  return own !== undefined && more.length === 0 && copies.filter(({ item }) => item === own.item).length === 1;
}

function projectDescription(userTask: ModdleElement): string | undefined {
  const documentation = userTask.documentation ?? [];
  const entry = documentation[0];
  if (
    documentation.length !== 1 ||
    entry === undefined ||
    entry.$type !== "bpmn:Documentation" ||
    (entry.textFormat !== undefined && entry.textFormat !== "text/plain") ||
    typeof entry.text !== "string" ||
    !hasOnlyOwnKeys(entry, ["$type", "id", "text", "textFormat"])
  ) {
    return undefined;
  }
  return entry.text;
}

function hasExactCarrierShape(
  rendering: ModdleElement,
  form: ModdleElement,
): boolean {
  const extensionElements = rendering.extensionElements;
  return (
    rendering.$type === "bpmn:Rendering" &&
    extensionElements?.$type === "bpmn:ExtensionElements" &&
    extensionElements.values?.length === 1 &&
    extensionElements.values[0] === form &&
    form.$type === "bpmnLean:StructuredForm" &&
    typeof form.body === "string" &&
    hasOnlyOwnKeys(rendering, ["$type", "id", "extensionElements"]) &&
    hasOnlyOwnKeys(extensionElements, ["$type", "values"]) &&
    hasOnlyOwnKeys(form, ["$type", "body"])
  );
}

function decodeStructuredFormSource(
  body: string | undefined,
): Readonly<{
  worklistPriority: number;
  form: StructuredFormDefinitionV1;
}> | undefined {
  if (body === undefined || !body.isWellFormed()) return undefined;
  try {
    const value = parseWireJson(new TextEncoder().encode(body), structuredFormSignedPositions(["form"]));
    if (!plainObject(value)) return undefined;
    const keys = Object.keys(value).toSorted();
    if (
      !sameKeys(keys, ["form", "schemaVersion"]) &&
      !sameKeys(keys, ["form", "schemaVersion", "worklistPriority"])
    ) {
      return undefined;
    }
    if (value.schemaVersion !== structuredFormSourceVersion) return undefined;
    const priority = value.worklistPriority ?? 50;
    if (
      typeof priority !== "number" ||
      !Number.isSafeInteger(priority) ||
      priority < 0 ||
      priority > 100 ||
      Object.is(priority, -0)
    ) {
      return undefined;
    }
    return Object.freeze({
      worklistPriority: priority,
      form: decodeStructuredFormDefinitionV1(value.form),
    });
  } catch {
    return undefined;
  }
}

function collectProjectForms(root: ModdleElement): ReadonlySet<ModdleElement> {
  const forms = new Set<ModdleElement>();
  const visited = new Set<object>();
  const visit = (value: unknown): void => {
    if (value === null || typeof value !== "object" || visited.has(value)) return;
    visited.add(value);
    if (Array.isArray(value)) {
      value.forEach(visit);
      return;
    }
    if (isModdleElement(value) && value.$type === "bpmnLean:StructuredForm") {
      forms.add(value);
    }
    for (const key of Object.keys(value)) {
      if (key !== "$parent" && key !== "$attrs" && key !== "$model" && key !== "$descriptor") {
        visit(Reflect.get(value, key));
      }
    }
  };
  visit(root);
  return forms;
}

function isModdleElement(value: object): value is ModdleElement {
  return "$type" in value && typeof value.$type === "string";
}

function validSourceBinding(
  sourceXml: string,
  binding: HumanTaskCatalogProjectionBinding,
): boolean {
  return (
    typeof sourceXml === "string" &&
    Buffer.byteLength(sourceXml, "utf8") <= maximumSourceBytes &&
    plainObject(binding) &&
    sameKeys(Object.keys(binding).toSorted(), ["processId", "semanticProfile", "sourceSha256"]) &&
    validIdentity(binding.processId) &&
    binding.semanticProfile === structuredHumanWorkProfile &&
    lowercaseSha256.test(binding.sourceSha256) &&
    createHash("sha256").update(sourceXml, "utf8").digest("hex") === binding.sourceSha256
  );
}

function validIdentity(value: unknown): value is string {
  return (
    typeof value === "string" &&
    value.length > 0 &&
    value.isWellFormed() &&
    Buffer.byteLength(value, "utf8") <= maximumIdentityBytes
  );
}

function plainObject(value: unknown): value is Record<string, unknown> {
  if (value === null || typeof value !== "object" || Array.isArray(value)) return false;
  const prototype = Object.getPrototypeOf(value);
  return prototype === Object.prototype || prototype === null;
}

function hasOnlyOwnKeys(value: object, allowed: readonly string[]): boolean {
  const allowedKeys = new Set(allowed);
  return Object.keys(value).every((key) => allowedKeys.has(key));
}

function sameKeys(actual: readonly string[], expected: readonly string[]): boolean {
  return actual.length === expected.length && actual.every((key, index) => key === expected[index]);
}

function invalid(
  evidence: HumanTaskCatalogProjectionInvalidEvidence,
): Extract<HumanTaskCatalogProjectionResult, Readonly<{ kind: "invalid" }>> {
  return Object.freeze({ kind: "invalid", evidence });
}
