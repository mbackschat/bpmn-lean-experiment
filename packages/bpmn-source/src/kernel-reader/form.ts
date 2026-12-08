/**
 * The form a User Task or a Start Event declares, as CIB's one `DefaultFormHandler` reads it on a User Task and on a
 * process's initial start (`DefaultFormHandler.java:76-200`, `BpmnParse.java:1052-1074`); the reader reads it on every
 * start, and admission refuses it on any but the initial one (`start.form.notInitial`). This module
 * is the one owner of a `camunda:formData` block's content (AD1, AD6): each attribute and child is consumed (a field's
 * `id` and `type`), inert or refused. Inert content is published nowhere and stays only in the exact source bytes: the
 * block's `businessKey`, a field's `label`, `defaultValue` and `datePattern`, and its `camunda:properties`,
 * `camunda:validation` and enum `camunda:value` children. CIB applies them only through `FormService`, which the kernel's
 * `TaskService.complete` contract never runs (WORK-SEMANTICS-SPEC), and Product 2 renders them from its own definition
 * projection. They are inert under every profile, since the form they belong to is profile-independent metadata
 * (CIB-EXT-0012), so they are not entries of the profile's inert table: that table classifies only the extensions a BPMN
 * element leaves unconsumed (`retainedExtensionsOf`), and a block read here is consumed whole. Anything else in the
 * block is refused, `reader.unknownAttribute` or `reader.unknownExtension`, although CIB ignores it. Inert content CIB
 * parses at deployment and refuses when the parse fails, a constraint and a field's label, default and date pattern, is
 * also recorded as a deployment fact (CIB-LIM-0075).
 */
import { asElementArray } from "../moddle-graph.js";
import { valueSource } from "./data.js";
import { parseJuel } from "./juel.js";
import type { ElementRecord } from "../moddle-graph.js";
import { ReadRefusal, ReadRefusalCode, extensionLocalName, extensionNamespaceOf, optionalId } from "./model.js";
import type { ReadContext } from "./model.js";
import { DeploymentForm } from "./wire.js";
import type { KernelJson } from "./wire.js";

/** The attributes and the children, by local name in the block's own namespace, one form element may hold. */
export type Content = Readonly<{ attributes: ReadonlySet<string>; children: ReadonlyMap<string, Content> }>;

export const content = (attributes: readonly string[], children: ReadonlyArray<readonly [string, Content]> = []): Content =>
  ({ attributes: new Set(attributes), children: new Map(children) });

/** A field's details CIB reads (`DefaultFormHandler.java:146-196`, `FormTypes.java:62-90`, `EnumFormType`'s `value`s). */
const formField: Content = content(["id", "type", "label", "defaultValue", "datePattern"], [
  ["properties", content([], [["property", content(["id", "value"])]])],
  ["validation", content([], [["constraint", content(["name", "config"])]])],
  ["value", content(["id", "name"])],
]);

const formData: Content = content(["businessKey"], [["formField", formField]]);

/**
 * Refuses whatever `element` holds beyond `allowed`: an attribute outside its unqualified names, a child outside its
 * names or in another namespace than the block's, and text other than whitespace; then checks each child likewise.
 */
export function classify(ctx: ReadContext, owner: string | null, element: ElementRecord, allowed: Content, namespace: string | undefined): void {
  const type = String(element.$type);
  for (const [name, value] of Object.entries(element)) {
    if (name.startsWith("$") || name === "xmlns" || name.startsWith("xmlns:") || value === undefined) continue;
    if (name.includes(":") || !allowed.attributes.has(name)) {
      throw new ReadRefusal(ReadRefusalCode.UnknownAttribute, owner, `${type} ${name}`);
    }
  }
  if (typeof element.$body === "string" && element.$body.trim() !== "") {
    throw new ReadRefusal(ReadRefusalCode.UnknownExtension, owner, `${type} text`);
  }
  for (const child of asElementArray(element.$children) ?? []) {
    const childContent = allowed.children.get(extensionLocalName(child));
    if (childContent === undefined || extensionNamespaceOf(child, ctx.definitions) !== namespace) {
      throw new ReadRefusal(ReadRefusalCode.UnknownExtension, owner, `${type} ${String(child.$type)}`);
    }
    classify(ctx, owner, child, childContent, namespace);
  }
}

/** The validators the pinned engine registers by default (`ProcessEngineConfigurationImpl.java:2645-2654`). */
const registeredValidators: ReadonlySet<string> = new Set(["min", "max", "minlength", "maxlength", "required", "readonly"]);

const childrenNamed = (element: ElementRecord, localName: string): ReadonlyArray<ElementRecord> =>
  (asElementArray(element.$children) ?? []).filter((child) => extensionLocalName(child) === localName);

/**
 * Records the constraints of a form field CIB refuses at deployment (`FormValidators.java:47-90`): a `validator` one
 * without a `config`, or with an empty one, and one whose `name` no default validator has, an absent name included.
 */
function noteConstraints(ctx: ReadContext, owner: string | null, field: ElementRecord): void {
  for (const constraint of childrenNamed(field, "validation").flatMap((validation) => childrenNamed(validation, "constraint"))) {
    if (constraint.name === "validator") {
      if (typeof constraint.config !== "string" || constraint.config.length === 0) {
        ctx.noteDeploymentFact(DeploymentForm.ValidatorWithoutConfig, owner);
      }
    } else if (typeof constraint.name !== "string" || !registeredValidators.has(constraint.name)) {
      ctx.noteDeploymentFact(DeploymentForm.ConstraintUnregistered, owner);
    }
  }
}

/** Java 21's `DateFormatSymbols.patternChars`: the letters `SimpleDateFormat` reads as fields. */
const datePatternLetters = "GyMdkHmsSEDFwWahKzZYuXL";

/**
 * Whether Java 21's `SimpleDateFormat` constructor accepts `pattern` (`SimpleDateFormat.compile` and `encode`): a quote
 * opens or closes literal text and two quotes are one literal quote, inside quoted text too; an unterminated quote is
 * rejected; an ASCII letter outside quotes must be a field letter; and a run of four or more `X` (an ISO 8601 zone) is
 * rejected. Any other character is literal text.
 */
export function datePatternAccepted(pattern: string): boolean {
  let quoted = false;
  let run = "";
  let length = 0;
  const isoZoneTooLong = (): boolean => run === "X" && length >= 4;
  for (let index = 0; index < pattern.length; index += 1) {
    const char = pattern[index]!;
    if (char === "'") {
      if (pattern[index + 1] === "'") index += 1;
      else quoted = !quoted;
      if (isoZoneTooLong()) return false;
      run = "";
      length = 0;
    } else if (quoted) {
      continue;
    } else if (!/^[A-Za-z]$/u.test(char)) {
      if (isoZoneTooLong()) return false;
      run = "";
      length = 0;
    } else if (!datePatternLetters.includes(char)) {
      return false;
    } else if (char === run) {
      length += 1;
    } else {
      if (isoZoneTooLong()) return false;
      run = char;
      length = 1;
    }
  }
  return !quoted && !isoZoneTooLong();
}

/**
 * Records the details of a form field CIB parses at deployment and refuses when they do not parse (CIB-LIM-0098): its
 * `label` and `defaultValue`, each a JUEL expression (`DefaultFormHandler.java:127-131`, `:145-149`), and a `date`
 * field's `datePattern`, a `SimpleDateFormat` (`FormTypes.java:49-50`). The details stay inert otherwise.
 */
function noteFieldParses(ctx: ReadContext, owner: string | null, field: ElementRecord): void {
  if (typeof field.label === "string" && parseJuel(field.label) === null) {
    ctx.noteDeploymentFact(DeploymentForm.LabelUnparsed, owner);
  }
  if (typeof field.defaultValue === "string" && parseJuel(field.defaultValue) === null) {
    ctx.noteDeploymentFact(DeploymentForm.DefaultValueUnparsed, owner);
  }
  if (field.type === "date" && typeof field.datePattern === "string" && !datePatternAccepted(field.datePattern)) {
    ctx.noteDeploymentFact(DeploymentForm.DatePatternRejected, owner);
  }
}

/** The `(id, type)` of each field of `element`'s `camunda:formData`, after classifying the whole block. */
function formFields(ctx: ReadContext, element: ElementRecord): KernelJson[] {
  const owner = optionalId(element);
  const blocks = ctx.extensions(element, "formData");
  // CIB reads one block and refuses a second at deployment (`DefaultFormHandler.java:95`, `util/xml/Element.java:109-111`).
  if (blocks.length > 1) ctx.noteDeploymentFact(DeploymentForm.FormDataRepeated, owner);
  for (const block of blocks) classify(ctx, owner, block, formData, extensionNamespaceOf(block, ctx.definitions));
  return blocks.flatMap((block) => childrenNamed(block, "formField")).map((field) => {
    noteConstraints(ctx, owner, field);
    noteFieldParses(ctx, owner, field);
    // An absent id or type reads as empty, which admission refuses as CIB's deployment does (`work.user.formField`).
    return [typeof field.id === "string" ? field.id : "", typeof field.type === "string" ? field.type : ""];
  });
}

/**
 * A `camunda:formRef` with its `formRefBinding` and `formRefVersion`, each as written (`BpmnParse.java:2851-2886`); the two
 * are read only beside a `formRef`, so without one they stay unconsumed and the reader refuses them.
 */
function formRef(ctx: ReadContext, element: ElementRecord): KernelJson {
  const key = ctx.attribute(element, "formRef");
  if (key === null) return null;
  return { key, binding: ctx.attribute(element, "formRefBinding"), version: ctx.attribute(element, "formRefVersion") };
}

/**
 * `element`'s form (`Kernel.FormMetadata`): its `camunda:formKey`, a literal or, holding an expression marker, an
 * expression as CIB evaluates it (`BpmnParse.java:2850-2858`), its fields and its `camunda:formRef`.
 */
export function formMetadata(ctx: ReadContext, element: ElementRecord): KernelJson {
  const key = ctx.attribute(element, "formKey");
  return { key: key === null ? null : valueSource(key), fields: formFields(ctx, element), ref: formRef(ctx, element) };
}
