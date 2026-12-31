import {
  readOwn,
  requireExactKeys,
  requireObject,
  requirePositiveSafeInteger,
} from "./decoder-primitives.js";
import {
  engineListMaximumMembers,
  engineTextMaximumBytes,
  engineValueMaximumBytes,
  textFieldRoom,
  utf8ByteLength,
} from "./engine-value-bounds.js";
import { decodeHumanTaskCatalogV1, StructuredFormMaximumFields, structuredFormSignedPositions } from "./human-task-catalog-decoders.js";
import { humanTaskCatalogSchemaVersion } from "./human-task-catalog.js";
import type { StructuredFieldV1 } from "./human-task-catalog.js";
import { serializeCanonicalJsonValue } from "./canonical-json.js";
import { decodePublicEmptyCompletion } from "./work-completion-without-form.js";
import { structuredTaskFormSchemaVersion } from "./work-form-contracts.js";
import type {
  HumanTaskCatalogBindingIdentityV1,
  PublicStructuredFormFieldValueV1,
} from "./work-form-contracts.js";
import {
  decodeFieldType,
  decodePublicWorkTask,
  requireBoolean,
  requireMetadataIdentity,
  requireWireString,
} from "./work-task-snapshot-decoders.js";
import type {
  PublicFormField,
  PublicFormValue,
  PublicTaskDetail,
} from "./work-tasks.js";
import { UndecodableValueError } from "./undecodable-value-error.js";

const lowercaseSha256 = /^[0-9a-f]{64}$/u;
const valueVersion = /^[\w-]{22}$/u;
const calendarDate = /^(\d{4})-(\d{2})-(\d{2})$/u;

/** Where a task detail holds its structured form's own Integers; the fields' current values are tagged. */
export const publicTaskDetailSignedPositions = /* @__PURE__ */ structuredFormSignedPositions(["form", "taskDefinition", "form"]);

/** Decodes legacy or structured form state without weakening the exact M3 arm. */
export function decodePublicTaskDetail(value: unknown): PublicTaskDetail {
  requireObject(value, "Work task detail");
  const formValue = readOwn(value, "form");
  const hasEmptyCompletion = formValue === null && Object.hasOwn(value, "emptyCompletion");
  requireExactKeys(value, "Work task detail", ["form", "workTask", ...(hasEmptyCompletion ? ["emptyCompletion"] : [])]);
  const workTask = decodePublicWorkTask(readOwn(value, "workTask"));
  if (formValue === null) {
    if (hasLegacyForm(workTask.task.metadata)) {
      throw new UndecodableValueError("Work task detail.form must preserve published form metadata");
    }
    return { workTask, form: null, ...(hasEmptyCompletion ? { emptyCompletion: decodePublicEmptyCompletion(readOwn(value, "emptyCompletion")) } : {}) };
  }
  requireObject(formValue, "Work task detail.form");
  if (Object.hasOwn(formValue, "schemaVersion")) {
    return decodeStructuredTaskDetail(workTask, formValue);
  }
  if (!hasLegacyForm(workTask.task.metadata)) {
    throw new UndecodableValueError(workTask.task.metadata === undefined
      ? "Work task detail.form must be null without published form metadata"
      : "Legacy Work task detail.form requires published form metadata");
  }
  requireExactKeys(formValue, "Work task detail.form", ["fields", "valueVersions"]);
  const fields = readOwn(formValue, "fields");
  if (!Array.isArray(fields) || fields.length !== 1) {
    throw new UndecodableValueError("Work task detail.form.fields must contain exactly one field");
  }
  const field = decodePublicFormField(fields[0], "Work task detail.form.fields[0]");
  const metadataField = workTask.task.metadata.form.fields[0];
  if (field.key !== metadataField.key || field.type !== metadataField.type) {
    throw new UndecodableValueError("Work task detail field must match the published metadata field");
  }
  const [version] = decodeValueVersions(readOwn(formValue, "valueVersions"), 1, "Work task detail.form.valueVersions");
  return { workTask, form: { fields: [field], valueVersions: [version!] } };
}

/** Decodes the versions of a form's values, `count` of them, or as many as a form can have fields. */
export function decodeValueVersions(value: unknown, count: number | null, label: string): string[] {
  if (!Array.isArray(value) || (count === null ? value.length > StructuredFormMaximumFields : value.length !== count)) {
    throw new UndecodableValueError(`${label} must have one version per field`);
  }
  return value.map((version: unknown) => {
    if (typeof version !== "string" || !valueVersion.test(version)) throw new UndecodableValueError(`${label} must be versions of values`);
    return version;
  });
}

/** Decodes a detached public form value, including the two M6 generic value arms. */
export function decodePublicFormValue(
  value: unknown,
  label = "public form value",
): PublicFormValue {
  requireObject(value, label);
  const kind = readOwn(value, "kind");
  switch (kind) {
    case "absent":
    case "null":
    case "unsupported":
      requireExactKeys(value, label, ["kind"]);
      return { kind };
    case "string":
      requireExactKeys(value, label, ["kind", "value"]);
      return { kind, value: requireWireString(readOwn(value, "value"), `${label}.value`, true) };
    case "boolean":
      requireExactKeys(value, label, ["kind", "value"]);
      return { kind, value: requireBoolean(readOwn(value, "value"), `${label}.value`) };
    case "integer": {
      requireExactKeys(value, label, ["kind", "value"]);
      const decoded = readOwn(value, "value");
      if (typeof decoded !== "number" || !Number.isSafeInteger(decoded) || Object.is(decoded, -0)) {
        throw new UndecodableValueError(`${label}.value must be a safe integer other than negative zero`);
      }
      return { kind, value: decoded };
    }
    case "stringList": {
      requireExactKeys(value, label, ["kind", "value"]);
      const items = readOwn(value, "value");
      if (!Array.isArray(items)) throw new UndecodableValueError(`${label}.value must be a list of strings`);
      const decoded = items.map((item, index) => requireWireString(item, `${label}.value[${index}]`, true));
      if (!isPublicStringList(decoded)) {
        throw new UndecodableValueError(`${label} must have at most ${engineListMaximumMembers} strings of at most ${engineTextMaximumBytes} UTF-8 bytes and ${engineValueMaximumBytes} canonical bytes`);
      }
      return { kind, value: decoded };
    }
    default:
      throw new UndecodableValueError(`${label}.kind is not a public form value kind`);
  }
}

/** Whether the form contract carries `items` as a `stringList`; the engine bounds its members but not the whole list. */
export function isPublicStringList(items: readonly string[]): boolean {
  return items.length <= engineListMaximumMembers &&
    items.every((item) => utf8ByteLength(item) <= engineTextMaximumBytes) &&
    serializeCanonicalJsonValue({ kind: "stringList", value: items }).length <= engineValueMaximumBytes;
}

function decodeStructuredTaskDetail(
  workTask: PublicTaskDetail["workTask"],
  formValue: object,
): PublicTaskDetail {
  requireExactKeys(formValue, "Work task detail.form", [
    "catalogIdentity",
    "fields",
    "schemaVersion",
    "taskDefinition",
    "valueVersions",
  ]);
  if (readOwn(formValue, "schemaVersion") !== structuredTaskFormSchemaVersion) {
    throw new UndecodableValueError("Work task detail.form.schemaVersion is unsupported");
  }
  if (workTask.task.metadata === undefined || hasLegacyForm(workTask.task.metadata)) {
    throw new UndecodableValueError("Structured Work task detail requires assignment-only metadata");
  }
  const catalogIdentity = decodeCatalogIdentity(readOwn(formValue, "catalogIdentity"));
  const catalog = decodeHumanTaskCatalogV1({
    schemaVersion: humanTaskCatalogSchemaVersion,
    processId: catalogIdentity.processId,
    semanticProfile: catalogIdentity.semanticProfile,
    sourceSha256: catalogIdentity.sourceSha256,
    tasks: [readOwn(formValue, "taskDefinition")],
  });
  const taskDefinition = catalog.tasks[0]!;
  requireExactCatalogBinding(workTask, catalogIdentity, taskDefinition.elementId);
  if (workTask.catalogPresentation?.worklistPriority !== taskDefinition.worklistPriority) {
    throw new UndecodableValueError("Structured Work task presentation must match its task definition");
  }
  const fieldsValue = readOwn(formValue, "fields");
  if (!Array.isArray(fieldsValue) || fieldsValue.length !== taskDefinition.form.fields.length) {
    throw new UndecodableValueError("Structured Work task detail must contain one value per catalog field");
  }
  const fields = fieldsValue.map((fieldValue, index) =>
    decodeStructuredFieldValue(
      fieldValue,
      taskDefinition.form.fields[index]!,
      `Work task detail.form.fields[${index}]`,
    )
  );
  return {
    workTask,
    form: {
      schemaVersion: structuredTaskFormSchemaVersion,
      catalogIdentity,
      taskDefinition,
      fields,
      valueVersions: decodeValueVersions(readOwn(formValue, "valueVersions"), fields.length, "Work task detail.form.valueVersions"),
    },
  };
}

export function decodeCatalogIdentity(value: unknown): HumanTaskCatalogBindingIdentityV1 {
  requireObject(value, "Work task detail.form.catalogIdentity");
  requireExactKeys(value, "Work task detail.form.catalogIdentity", [
    "processId",
    "semanticProfile",
    "sourceSha256",
    "version",
  ]);
  const sourceSha256 = requireWireString(
    readOwn(value, "sourceSha256"),
    "Work task detail.form.catalogIdentity.sourceSha256",
    false,
  );
  if (!lowercaseSha256.test(sourceSha256)) {
    throw new UndecodableValueError("Work task detail.form.catalogIdentity.sourceSha256 must be lowercase SHA-256");
  }
  return {
    processId: requireMetadataIdentity(
      readOwn(value, "processId"),
      "Work task detail.form.catalogIdentity.processId",
    ),
    version: requirePositiveSafeInteger(
      readOwn(value, "version"),
      "Work task detail.form.catalogIdentity.version",
    ),
    sourceSha256,
    semanticProfile: requireMetadataIdentity(
      readOwn(value, "semanticProfile"),
      "Work task detail.form.catalogIdentity.semanticProfile",
    ),
  };
}

function decodeStructuredFieldValue(
  value: unknown,
  field: StructuredFieldV1,
  label: string,
): PublicStructuredFormFieldValueV1 {
  requireObject(value, label);
  requireExactKeys(value, label, ["compatibility", "currentValue", "key"]);
  const key = requireMetadataIdentity(readOwn(value, "key"), `${label}.key`);
  if (key !== field.key) throw new UndecodableValueError(`${label}.key must preserve catalog field order`);
  const currentValue = decodePublicFormValue(readOwn(value, "currentValue"), `${label}.currentValue`);
  const compatibility = isCompatible(field, currentValue) ? "compatible" : "incompatible";
  if (readOwn(value, "compatibility") !== compatibility) {
    throw new UndecodableValueError(`${label}.compatibility must preserve the catalog/value relationship`);
  }
  return { key, currentValue, compatibility };
}

function decodePublicFormField(value: unknown, label: string): PublicFormField {
  requireObject(value, label);
  requireExactKeys(value, label, ["compatibility", "currentValue", "key", "type"]);
  const key = requireMetadataIdentity(readOwn(value, "key"), `${label}.key`);
  const type = decodeFieldType(readOwn(value, "type"), `${label}.type`);
  const currentValue = decodePublicFormValue(readOwn(value, "currentValue"), `${label}.currentValue`);
  const expectedCompatibility = currentValue.kind === "absent" || currentValue.kind === "null" ||
    currentValue.kind === type ? "compatible" : "incompatible";
  if (readOwn(value, "compatibility") !== expectedCompatibility) {
    throw new UndecodableValueError(`${label}.compatibility must preserve the declared type/value relationship`);
  }
  switch (type) {
    case "string":
      switch (currentValue.kind) {
        case "absent":
        case "null":
        case "string":
          return { key, type, currentValue, compatibility: "compatible" };
        case "boolean":
        case "integer":
        case "stringList":
        case "unsupported":
          return { key, type, currentValue, compatibility: "incompatible" };
      }
    case "boolean":
      switch (currentValue.kind) {
        case "absent":
        case "null":
        case "boolean":
          return { key, type, currentValue, compatibility: "compatible" };
        case "string":
        case "integer":
        case "stringList":
        case "unsupported":
          return { key, type, currentValue, compatibility: "incompatible" };
      }
  }
}

/**
 * Whether a form belongs to `task`: to the file of the called process that the engine names with it, and otherwise to the very version
 * that the hosting instance runs. A called file is known by its checksum alone, since the engine counts its versions otherwise.
 */
export function isFormOfTask(
  task: PublicTaskDetail["workTask"]["task"],
  hosting: PublicTaskDetail["workTask"]["hostingInstance"]["definition"],
  { catalogIdentity, elementId }: Readonly<{ catalogIdentity: HumanTaskCatalogBindingIdentityV1; elementId: string }>,
): boolean {
  if (elementId !== task.id.elementId) return false;
  if (task.calledProcess !== undefined) return catalogIdentity.sourceSha256 === task.calledProcess.sourceSha256;
  return catalogIdentity.processId === hosting.processId && catalogIdentity.version === hosting.version &&
    catalogIdentity.sourceSha256 === hosting.source.sha256 && catalogIdentity.semanticProfile === hosting.semanticProfile;
}

function requireExactCatalogBinding(
  workTask: PublicTaskDetail["workTask"],
  identity: HumanTaskCatalogBindingIdentityV1,
  elementId: string,
): void {
  if (!isFormOfTask(workTask.task, workTask.hostingInstance.definition, { catalogIdentity: identity, elementId })) {
    throw new UndecodableValueError("Structured Work task detail must preserve exact catalog binding");
  }
}

function hasLegacyForm(
  metadata: PublicTaskDetail["workTask"]["task"]["metadata"],
): metadata is Extract<NonNullable<typeof metadata>, { form: unknown }> {
  return metadata !== undefined && "form" in metadata;
}

/**
 * An Integer outside its field's range counts as compatible: the actor can replace it, so completion refuses the field
 * (`valueOutOfRange`) while the form stays usable.
 */
function isCompatible(field: StructuredFieldV1, value: PublicFormValue): boolean {
  if (value.kind === "absent" || value.kind === "null") return true;
  switch (field.kind) {
    case "text":
      return value.kind === "string" && scalarLength(value.value) >= field.minLength && textFieldRoom(value.value, field.maxLength) >= 0;
    case "boolean":
      return value.kind === "boolean";
    case "integer":
      return value.kind === "integer";
    case "date":
      return value.kind === "string" && isCalendarDate(value.value);
    case "singleChoice":
      return value.kind === "string" && field.options.some(({ value: option }) => option === value.value);
    case "multipleChoice":
      return value.kind === "stringList" && value.value.length <= field.maxItems &&
        new Set(value.value).size === value.value.length &&
        value.value.every((selected) => field.options.some(({ value: option }) => option === selected)) &&
        followsOptionOrder(field.options.map(({ value: option }) => option), value.value);
  }
}

function followsOptionOrder(options: readonly string[], selected: readonly string[]): boolean {
  const order = new Map(options.map((value, index) => [value, index]));
  return selected.every((value, index) =>
    index === 0 || (order.get(selected[index - 1]!) ?? -1) < (order.get(value) ?? -1)
  );
}

function isCalendarDate(value: string): boolean {
  const match = calendarDate.exec(value);
  if (match === null) return false;
  const year = Number(match[1]);
  const month = Number(match[2]);
  const day = Number(match[3]);
  const days = [31, isLeapYear(year) ? 29 : 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31];
  return month >= 1 && month <= 12 && day >= 1 && day <= (days[month - 1] ?? 0);
}

function isLeapYear(year: number): boolean {
  return year % 4 === 0 && (year % 100 !== 0 || year % 400 === 0);
}

function scalarLength(value: string): number {
  return [...value].length;
}
