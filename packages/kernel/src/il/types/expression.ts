/**
 * Values and expressions, transcribed from `Kernel/IL/Types/Expression.lean`: the data values a program carries and
 * the expressions that read and produce them, plus the value sources and mappings built on them. Part of
 * `il/types.ts`, which re-exports it.
 */
import type { JuelNode } from "./juel.js";

/** Exhaustiveness witness for every `switch` over a kernel enum; no kernel switch has a `default:` arm. */
export function assertNever(value: never): never {
  throw new TypeError(`unhandled kernel variant ${JSON.stringify(value)}`);
}

/**
 * Which Java class carries an Integer value: CIB keeps `Integer`, `Long` and `Short` apart, and Java `equals` and a
 * value's stored type observe it. `Unknown` where no input, evaluation or selected relation fixes the class. JUEL's
 * evaluation carries the same class.
 */
export enum IntClass {
  Unknown = "unknown",
  Integer = "integer",
  Long = "long",
  Short = "short",
}

/** An Integer's class on the wire, absent (`null`) when `Unknown`, so a value without one keeps its bytes. */
export function intClassWireName(carrier: IntClass): string | null {
  switch (carrier) {
    case IntClass.Unknown: return null;
    case IntClass.Integer: return "integer";
    case IntClass.Long: return "long";
    case IntClass.Short: return "short";
  }
  return assertNever(carrier);
}

/** Whether `value` lies in the range of the Java class: a Java `int` for `Integer`, a `short` for `Short`. */
export function intClassInRange(carrier: IntClass, value: number): boolean {
  switch (carrier) {
    case IntClass.Integer: return value >= -2147483648 && value <= 2147483647;
    case IntClass.Short: return value >= -32768 && value <= 32767;
    case IntClass.Long: case IntClass.Unknown: return true;
  }
  return assertNever(carrier);
}

/**
 * The type of a null value (`NullType` in Lean): CIB stores a submitted empty form field of type `long` as a typed null
 * whose type it keeps, beside the untyped `null` of every other source. No expression observes the type; every typed
 * null is outside the admitted value domain until Product 2's forms deliver one.
 */
// guard-exception(3): the type a typed null keeps, which no expression reads, not a copy of JUEL's `JVal`.
export enum NullTypeTag {
  Untyped = "untyped",
  Boolean = "boolean",
  Int = "int",
  Double = "double",
  String = "string",
  Date = "date",
}

export type NullType =
  | { readonly tag: NullTypeTag.Untyped }
  | { readonly tag: NullTypeTag.Boolean }
  | { readonly tag: NullTypeTag.Int; readonly carrier: IntClass }
  | { readonly tag: NullTypeTag.Double }
  | { readonly tag: NullTypeTag.String }
  | { readonly tag: NullTypeTag.Date };

/**
 * The type of an opaque value (Lean's `OpaqueType`): CIB's File and Bytes values and Spin's JSON and XML values, whose
 * content the host holds (R-N6). Each member is its wire name, CIB's name of the value type (`OpaqueType.wireName`).
 */
export enum OpaqueType {
  File = "file",
  Bytes = "bytes",
  Json = "json",
  Xml = "xml",
}

/** A typed data value, as the scenario contract's `variableValue` carries it; the one nested type. */
// guard-exception(3): the portable value vocabulary JUEL's `JVal` is built on (its List and Map carry these values), not a copy of it.
export enum ValueTag {
  Null = "null",
  Bool = "bool",
  Int = "int",
  Decimal = "decimal",
  Double = "double",
  Date = "date",
  String = "string",
  StringList = "stringList",
  List = "list",
  Map = "map",
  Opaque = "opaque",
}

/** An Integer's class other than `Unknown`, the form a value stores (`intValue`). */
export type KnownIntClass = Exclude<IntClass, IntClass.Unknown>;
/** A null's type other than `Untyped`, the form a value stores (`nullValue`). */
export type KnownNullType = Exclude<NullType, { readonly tag: NullTypeTag.Untyped }>;

declare const keptDoubleBrand: unique symbol;

/** Lean's `KeptDouble`: the bits of a Java `double` a value may hold, which `keptDouble` alone makes. */
export type KeptDouble = bigint & { readonly [keptDoubleBrand]: true };

/**
 * Lean's `KeptDouble.of?`: `bits` as a value may hold them, `null` for `-0.0`, which CIB keeps until its transaction ends
 * and its database then stores as `0.0`, and for a NaN other than Java's canonical one. A number outside 64 bits, which
 * Lean's `UInt64` cannot be, is no Double either.
 */
export function keptDouble(bits: bigint): KeptDouble | null {
  const kept = bits >= 0n && bits < 1n << 64n && bits !== 0x8000000000000000n && ((bits & 0x7fffffffffffffffn) <= 0x7ff0000000000000n || bits === 0x7ff8000000000000n);
  return kept ? bits as KeptDouble : null;
}

/**
 * Lean's `Value`, with one difference of representation: an Integer's `Unknown` class and a null's `Untyped` type are the
 * absent field, so the host's encoded state, which writes this object as it is (`kernel-port.ts`, `encodeState`), spends no
 * byte on a default (measured 2026-12-09: an always-present `carrier` took the realistic capacity journey over its 256 KiB
 * state bound). Read the two fields only through `carrierOf` and `valueNullType`, and build values with `intValue` and
 * `nullValue`.
 */
export type Value =
  | { readonly tag: ValueTag.Null; readonly type?: KnownNullType }
  | { readonly tag: ValueTag.Bool; readonly value: boolean }
  | { readonly tag: ValueTag.Int; readonly value: number; readonly carrier?: KnownIntClass }
  | { readonly tag: ValueTag.Decimal; readonly coefficient: bigint; readonly scale: number }
  /** A Java `double` by its IEEE 754 binary64 bits, an unsigned 64-bit integer, so equality and the wire stay exact. */
  | { readonly tag: ValueTag.Double; readonly bits: KeptDouble }
  /** A Java `Date` by its milliseconds since the Unix epoch, UTC: a Java `long`, so a signed decimal string on the wire. */
  | { readonly tag: ValueTag.Date; readonly epochMs: bigint }
  | { readonly tag: ValueTag.String; readonly value: string }
  | { readonly tag: ValueTag.StringList; readonly items: readonly string[] }
  | { readonly tag: ValueTag.List; readonly items: readonly Value[] }
  | { readonly tag: ValueTag.Map; readonly entries: readonly (readonly [string, Value])[] }
  /**
   * A File, Bytes, JSON or XML value (`OpaqueValue`). The host holds the content and no kernel site reads it: a site that
   * expects a kind takes it as another Java object, as it takes a List or a Map, and a read of its content is refused
   * (`value-opaque`, CIB-LIM-0196).
   */
  | { readonly tag: ValueTag.Opaque; readonly value: OpaqueValue };

/** Lean's `OpaqueValue`: an opaque value's type, its content's digest and its content's size in bytes. */
export type OpaqueValue = { readonly type: OpaqueType; readonly digest: string; readonly size: number };

/** The untyped null (`.null .untyped` in Lean), the null every source but a typed one writes. */
export const untypedNull: Value = { tag: ValueTag.Null };

/** Lean's `.int value carrier`. */
export function intValue(value: number, carrier: IntClass): Value {
  return carrier === IntClass.Unknown ? { tag: ValueTag.Int, value } : { tag: ValueTag.Int, value, carrier };
}

/** Lean's `.null type`. */
export function nullValue(type: NullType): Value {
  return type.tag === NullTypeTag.Untyped ? untypedNull : { tag: ValueTag.Null, type };
}

/** An Integer value's class: `Unknown` when it stores none. */
export function carrierOf(value: { readonly carrier?: KnownIntClass }): IntClass {
  return value.carrier ?? IntClass.Unknown;
}

/** A null value's type: `Untyped` when it stores none. */
export function valueNullType(value: { readonly type?: KnownNullType }): NullType {
  return value.type ?? { tag: NullTypeTag.Untyped };
}

/** The Simple Boolean subset, evaluated inside the kernel ([decision](../../../../docs/SIMPLE-BOOLEAN-EXPRESSION-DECISION.md)). */
export enum SimpleBooleanTag {
  Literal = "literal",
  IsPresent = "isPresent",
  IsNull = "isNull",
  StringEquals = "stringEquals",
}

export type SimpleBoolean =
  | { readonly tag: SimpleBooleanTag.Literal; readonly value: boolean }
  | { readonly tag: SimpleBooleanTag.IsPresent; readonly name: string }
  | { readonly tag: SimpleBooleanTag.IsNull; readonly name: string }
  | { readonly tag: SimpleBooleanTag.StringEquals; readonly name: string; readonly value: string };

/**
 * An expression whose form the kernel reads no text of, carried as written for admission to refuse under every
 * profile: an `informal` condition, a `tExpression`, which is not executable (BPMN 2.0.2 §8.4.6; CIB refuses any
 * condition type but `tFormalExpression`, `BpmnParse.java:4404-4407`); a script `resource`, the `camunda:resource` CIB
 * runs as the condition when a `language` is named (`BpmnParse.java:4413-4416`); and the value of a Data Association
 * that has no transformation and not exactly one source, which BPMN 2.0.2 §10.4.2 does not define (`Mapping.sources`).
 */
export enum UnreadExpressionTag { Informal = "informal", Resource = "resource", Unsourced = "unsourced" }

/**
 * A condition CIB runs from the script `resource` names (`BpmnParse.java:4413-4416`), with the element's own
 * `language`, `null` when absent, and its inline `body`.
 */
export interface ResourceExpression { readonly language: string | null; readonly resource: string; readonly body: string; }

export type UnreadExpression =
  | { readonly tag: UnreadExpressionTag.Informal; readonly body: string }
  | { readonly tag: UnreadExpressionTag.Resource; readonly payload: ResourceExpression }
  | { readonly tag: UnreadExpressionTag.Unsourced };

/**
 * The one refusal code of each unread form, which admission returns at every site that reads an expression and
 * evaluation returns as its run-time twin: `expression.informal`, `expression.resource` and `data.associationSources`.
 */
export function unreadExpressionRefusal(form: UnreadExpression): string {
  switch (form.tag) {
    case UnreadExpressionTag.Informal:
      return "expression.informal";
    case UnreadExpressionTag.Resource:
      return "expression.resource";
    case UnreadExpressionTag.Unsourced:
      return "data.associationSources";
  }
  return assertNever(form);
}

/**
 * Where a script's text is (Lean's `ScriptSource`): inline, or the name of the deployment resource CIB loads instead, a
 * non-empty `camunda:resource` winning over the text (`ScriptUtil.getScript`, `ScriptUtil.java:66-75`).
 */
export enum ScriptSourceTag { Inline = "inline", Resource = "resource" }

export type ScriptSource =
  | { readonly tag: ScriptSourceTag.Inline; readonly text: string }
  | { readonly tag: ScriptSourceTag.Resource; readonly name: string };

/**
 * The refusal of a script at a site that refuses `code` (Lean's `ScriptSource.refusal`): an inline text the site's own,
 * a resource `expression.resource`, which no profile reads.
 */
export function scriptSourceRefusal(code: string, source: ScriptSource): string {
  switch (source.tag) {
    case ScriptSourceTag.Inline:
      return code;
    case ScriptSourceTag.Resource:
      return "expression.resource";
  }
  return assertNever(source);
}

/**
 * An expression; the kernel evaluates every arm but `foreign`, unread text, and `unread`, `juel` only under
 * `Evaluator.juel` and `script` through its host's answer; admission refuses every `script`.
 */
export enum ExpressionTag {
  Literal = "literal",
  SimpleBoolean = "simpleBoolean",
  Variable = "variable",
  Juel = "juel",
  Foreign = "foreign",
  Unread = "unread",
  Script = "script",
}

export type Expression =
  | { readonly tag: ExpressionTag.Literal; readonly value: Value }
  | { readonly tag: ExpressionTag.SimpleBoolean; readonly body: SimpleBoolean }
  | { readonly tag: ExpressionTag.Variable; readonly name: string }
  | { readonly tag: ExpressionTag.Juel; readonly nodes: readonly JuelNode[] }
  | { readonly tag: ExpressionTag.Foreign; readonly language: string; readonly source: string }
  | { readonly tag: ExpressionTag.Unread; readonly form: UnreadExpression }
  /**
   * A script in `format` that the host evaluates (`HostRequest.script`), which the reader builds only from a condition's
   * own `language` (SCRIPT-SEMANTICS-SPEC "Host-evaluated values inside a transition", item 8).
   */
  | { readonly tag: ExpressionTag.Script; readonly format: string; readonly source: ScriptSource };

/** A configuration value given either literally or by an expression. */
export enum ValueSourceTag { Literal = "literal", Expression = "expression" }

export type ValueSource =
  | { readonly tag: ValueSourceTag.Literal; readonly value: string }
  | { readonly tag: ValueSourceTag.Expression; readonly body: Expression };

/**
 * Which syntax wrote a mapping, which settles what an unset source means: an unavailable Data Input (BPMN 2.0.2
 * §10.4.2), an unresolved `camunda:inputParameter`, `outputParameter` or `camunda:in`/`out` `sourceExpression`
 * expression, or a `camunda:in`/`out` `source` copy that reads null (CIB-EXT-0021).
 */
export enum MappingDialect {
  DataAssociation = "dataAssociation",
  IoParameter = "ioParameter",
  CallVariable = "callVariable",
}

/**
 * A `camunda:script` value of a structured parameter (`BpmnParseUtil.java:224-239`): its `scriptFormat`, `""` when
 * absent, its inline text, `null` when absent, and the `resource` it names instead, as `ScriptWork` carries a Script
 * Task's.
 */
// guard-exception(19): refused at its node (`mapping.parameter.script`); `scriptFormat` read by deployment.
export interface ParameterScript { readonly format: string; readonly source: string | null; readonly resource: string | null; }

/**
 * A `camunda:map` entry: its `key` attribute's raw text, by which CIB orders and de-duplicates the entries
 * (`BpmnParseUtil.java:182-190`, `ElValueProvider.java:51-54`), the key's reading as the EL expression CIB evaluates
 * (`keyValue`), and the index of the node holding its value. A missing `key` attribute is carried as `""`, which CIB
 * refuses deploying as it refuses an empty one (`BpmnParseUtil.java:185-188`).
 */
export interface ParameterEntry { readonly key: string; readonly keyValue: Expression; readonly value: number; }

export enum ParameterNodeTag { Value = "value", List = "list", Map = "map", Script = "script", Several = "several" }

/**
 * One node of a structured parameter value, the value provider CIB parses (`BpmnParseUtil.java:152-222`): a flat table
 * in post-order, each child the index of an earlier node, the root last. A `value` is a text leaf read as a scalar
 * parameter's text is; list items and map entries keep document order. `Several` is a parameter or map entry holding
 * more than one child element, each read as a list item is, which CIB refuses deploying ("Nested parameter can at most
 * have one child element", `BpmnParseUtil.java:152-163`).
 */
export type ParameterNode =
  | { readonly tag: ParameterNodeTag.Value; readonly body: Expression }
  | { readonly tag: ParameterNodeTag.List; readonly items: readonly number[] }
  | { readonly tag: ParameterNodeTag.Map; readonly entries: readonly ParameterEntry[] }
  | { readonly tag: ParameterNodeTag.Script; readonly payload: ParameterScript }
  | { readonly tag: ParameterNodeTag.Several; readonly values: readonly number[] };

export enum MappingSourceTag { Expression = "expression", Structured = "structured" }

/**
 * What a mapping's target receives: an expression's value, or, for a `camunda:inputParameter` or `outputParameter`
 * whose value is a `camunda:list`, `map` or `script`, the value built from its node table, root last. Both share one
 * parameter list in document order (`BpmnParseUtil.java:89-110`). `admission/data.ts`'s `structured` decides which
 * structured sources run; outside `ioParameter`, where no syntax writes one, it refuses every one
 * (`mapping.structuredParameter.dialect`).
 */
export type MappingSource =
  | { readonly tag: MappingSourceTag.Expression; readonly body: Expression }
  | { readonly tag: MappingSourceTag.Structured; readonly nodes: readonly ParameterNode[] };

/**
 * `target := source`, evaluated in the scope the owning element names. `sources` are a Data Association's `sourceRef`
 * items in document order, `[]` for any other dialect: `source` reads the one source, or is the transformation, or,
 * with neither, is `unread unsourced` (BPMN 2.0.2 §10.4.2). `scopeLocal` marks a `camunda:in` or `camunda:out` copy
 * written `local="true"`: an input reads only the calling execution's own variables (`BpmnParse.java:4088-4090`,
 * `CallableElementParameter.java:54-55`), an output writes its target local to the Call Activity's execution
 * (`BpmnParse.java:4107-4108`, `CallableElementActivityBehavior.java:136-139`). Admission refuses it (`mapping.local`).
 */
export interface Mapping {
  readonly target: string;
  readonly source: MappingSource;
  readonly dialect: MappingDialect;
  readonly sources: readonly string[];
  readonly scopeLocal: boolean;
}

/** The expression a mapping's source evaluates, `null` for a structured source. */
export function mappingExpression(source: MappingSource): Expression | null {
  switch (source.tag) {
    case MappingSourceTag.Expression: return source.body;
    case MappingSourceTag.Structured: return null;
  }
  return assertNever(source);
}

export enum VariableCopyTag { Copy = "copy", AllVariables = "allVariables" }

/**
 * One entry of a Call's or a Signal throw's copy list in document order: a copy of one value (a Data Association or a
 * `camunda:in`/`out` entry), or a `variables="all"` entry copying every variable, only the source execution's own
 * variables (input) or each written local to the Call's execution (output) when `scopeLocal` (`BpmnParse.java:4070-4093`).
 * CIB applies the entries in order, each `variables="all"` one where it stands with its own flag
 * (`CallableElement.java:127-135`, `CallableElementParameter.java:54-64`), so repeated entries are kept.
 */
export type VariableCopy =
  | { readonly tag: VariableCopyTag.Copy; readonly mapping: Mapping }
  | { readonly tag: VariableCopyTag.AllVariables; readonly scopeLocal: boolean };

/** The value copies of a copy list, in order, without its `variables="all"` entries. */
export function copiedMappings(copies: readonly VariableCopy[]): readonly Mapping[] {
  return copies.flatMap((entry): readonly Mapping[] => {
    switch (entry.tag) {
      case VariableCopyTag.Copy: return [entry.mapping];
      case VariableCopyTag.AllVariables: return [];
    }
    return assertNever(entry);
  });
}

/** The `scopeLocal` flag of each `variables="all"` entry of a copy list, in order. */
export function allVariables(copies: readonly VariableCopy[]): readonly boolean[] {
  return copies.flatMap((entry): readonly boolean[] => {
    switch (entry.tag) {
      case VariableCopyTag.Copy: return [];
      case VariableCopyTag.AllVariables: return [entry.scopeLocal];
    }
    return assertNever(entry);
  });
}
