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
}

export type Value =
  | { readonly tag: ValueTag.Null }
  | { readonly tag: ValueTag.Bool; readonly value: boolean }
  | { readonly tag: ValueTag.Int; readonly value: number }
  | { readonly tag: ValueTag.Decimal; readonly coefficient: bigint; readonly scale: number }
  /** A Java `double` by its IEEE 754 binary64 bits, an unsigned 64-bit integer, so equality and the wire stay exact. */
  | { readonly tag: ValueTag.Double; readonly bits: bigint }
  /** A Java `Date` by its milliseconds since the Unix epoch, UTC: a Java `long`, so a signed decimal string on the wire. */
  | { readonly tag: ValueTag.Date; readonly epochMs: bigint }
  | { readonly tag: ValueTag.String; readonly value: string }
  | { readonly tag: ValueTag.StringList; readonly items: readonly string[] }
  | { readonly tag: ValueTag.List; readonly items: readonly Value[] }
  | { readonly tag: ValueTag.Map; readonly entries: readonly (readonly [string, Value])[] };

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
 * An expression; the kernel evaluates every arm but `foreign`, unread text, and `unread`, and `juel` only under
 * `Evaluator.juel`.
 */
export enum ExpressionTag {
  Literal = "literal",
  SimpleBoolean = "simpleBoolean",
  Variable = "variable",
  Juel = "juel",
  Foreign = "foreign",
  Unread = "unread",
}

export type Expression =
  | { readonly tag: ExpressionTag.Literal; readonly value: Value }
  | { readonly tag: ExpressionTag.SimpleBoolean; readonly body: SimpleBoolean }
  | { readonly tag: ExpressionTag.Variable; readonly name: string }
  | { readonly tag: ExpressionTag.Juel; readonly nodes: readonly JuelNode[] }
  | { readonly tag: ExpressionTag.Foreign; readonly language: string; readonly source: string }
  | { readonly tag: ExpressionTag.Unread; readonly form: UnreadExpression };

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
 * `target := source`, evaluated in the scope the owning element names. `sources` are a Data Association's `sourceRef`
 * items in document order, `[]` for any other dialect: `source` reads the one source, or is the transformation, or,
 * with neither, is `unread unsourced` (BPMN 2.0.2 §10.4.2). `scopeLocal` marks a `camunda:in` or `camunda:out` copy
 * written `local="true"`: an input reads only the calling execution's own variables (`BpmnParse.java:4088-4090`,
 * `CallableElementParameter.java:54-55`), an output writes its target local to the Call Activity's execution
 * (`BpmnParse.java:4107-4108`, `CallableElementActivityBehavior.java:136-139`). Admission refuses it (`mapping.local`).
 */
export interface Mapping {
  readonly target: string;
  readonly source: Expression;
  readonly dialect: MappingDialect;
  readonly sources: readonly string[];
  readonly scopeLocal: boolean;
}

/**
 * A `camunda:script` value of a structured parameter (`BpmnParseUtil.java:224-239`): its `scriptFormat`, its inline
 * text, `null` when absent, and the `resource` it names instead, as `ScriptWork` carries a Script Task's.
 */
export interface ParameterScript { readonly format: string; readonly source: string | null; readonly resource: string | null; }

/** A `camunda:map` entry: its `key` attribute's text and the index of the node holding its value. */
export interface ParameterEntry { readonly key: string; readonly value: number; }

export enum ParameterNodeTag { Value = "value", List = "list", Map = "map", Script = "script" }

/**
 * One node of a structured parameter value, the value provider CIB parses (`BpmnParseUtil.java:152-222`): a flat table
 * in post-order, each child the index of an earlier node, the root last. A `value` is a text leaf read as a scalar
 * parameter's text is (`Mapping.source`); list items and map entries keep document order.
 */
export type ParameterNode =
  | { readonly tag: ParameterNodeTag.Value; readonly body: Expression }
  | { readonly tag: ParameterNodeTag.List; readonly items: readonly number[] }
  | { readonly tag: ParameterNodeTag.Map; readonly entries: readonly ParameterEntry[] }
  | { readonly tag: ParameterNodeTag.Script; readonly payload: ParameterScript };

/**
 * A `camunda:inputParameter` or `outputParameter` whose value is a `camunda:list`, `map` or `script`, beside the scalar
 * ones its direction's mappings carry: `position` is the index among those mappings before which it runs, in document
 * order (`BpmnParseUtil.java:89-110`). Admission refuses every one (`mapping.structuredParameter`).
 */
export interface StructuredParameter {
  readonly target: string;
  // guard-exception(19): a structured parameter is refused whole (`mapping.structuredParameter`, admission/data.ts).
  readonly position: number;
  readonly nodes: readonly ParameterNode[];
}
