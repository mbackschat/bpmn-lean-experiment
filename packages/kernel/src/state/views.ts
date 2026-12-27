/**
 * Value views, transcribed from `Kernel/State/Views.lean`: what a site that expects a text, a Boolean, a number or a
 * moment finds in a value, one owner per question, which names every kind of `Value`, so a new kind answers here and not
 * at each site. A view never merges two answers a site gives apart: a site that needs a finer one gets it from its view,
 * never from a second look at the value. The sites share it through `hooks.ts`, which re-exports it.
 */
import { ValueTag, assertNever, type Value } from "../il/types.js";
import { FailureTag, committed, failed, type Result } from "../state.js";

/** The forms of a value where CIB casts to a String: `Other` is every object the cast refuses. */
export enum TextViewTag { Text = "text", Null = "null", Other = "other" }

export type TextView = { readonly tag: TextViewTag.Text; readonly value: string } | { readonly tag: TextViewTag.Null | TextViewTag.Other };

export function asText(value: Value): Result<TextView> {
  switch (value.tag) {
    case ValueTag.String:
      return committed({ tag: TextViewTag.Text, value: value.value });
    case ValueTag.Null:
      return committed({ tag: TextViewTag.Null });
    case ValueTag.Bool:
    case ValueTag.Int:
    case ValueTag.Decimal:
    case ValueTag.Double:
    case ValueTag.StringList:
    case ValueTag.List:
    case ValueTag.Map:
    case ValueTag.Opaque:
      return committed({ tag: TextViewTag.Other });
    case ValueTag.Date:
      // dynamic-only(mechanism PLAN:A3): admission refuses every Date source (`value.date`)
      return failed(FailureTag.Unsupported, "value-kind");
  }
  return assertNever(value);
}

/** A value where CIB expects a `Boolean`: `null` is every other object and Java's `null`, which no such site tells apart. */
export function asBool(value: Value): Result<boolean | null> {
  switch (value.tag) {
    case ValueTag.Bool:
      return committed(value.value);
    case ValueTag.Null:
    case ValueTag.Int:
    case ValueTag.Decimal:
    case ValueTag.Double:
    case ValueTag.String:
    case ValueTag.StringList:
    case ValueTag.List:
    case ValueTag.Map:
    case ValueTag.Opaque:
      return committed(null);
    case ValueTag.Date:
      // dynamic-only(mechanism PLAN:A3): admission refuses every Date source (`value.date`)
      return failed(FailureTag.Unsupported, "value-kind");
  }
  return assertNever(value);
}

/** The forms of a value where CIB reads a `Number`, or parses one from a String. */
// guard-exception(3): what a value answers to one question, not a copy of the syntax `JuelNodeTag`.
export enum NumberViewTag { Integer = "integer", Fixed = "fixed", Double = "double", Text = "text", Null = "null", Other = "other" }

export type NumberView =
  | { readonly tag: NumberViewTag.Integer; readonly value: bigint }
  | { readonly tag: NumberViewTag.Fixed; readonly coefficient: bigint; readonly scale: number }
  | { readonly tag: NumberViewTag.Double; readonly bits: bigint }
  | { readonly tag: NumberViewTag.Text; readonly value: string }
  | { readonly tag: NumberViewTag.Null | NumberViewTag.Other };

export function asNumber(value: Value): Result<NumberView> {
  switch (value.tag) {
    case ValueTag.Int:
      return committed({ tag: NumberViewTag.Integer, value: BigInt(value.value) });
    case ValueTag.Decimal:
      return committed({ tag: NumberViewTag.Fixed, coefficient: value.coefficient, scale: value.scale });
    case ValueTag.Double:
      return committed({ tag: NumberViewTag.Double, bits: value.bits });
    case ValueTag.String:
      return committed({ tag: NumberViewTag.Text, value: value.value });
    case ValueTag.Null:
      return committed({ tag: NumberViewTag.Null });
    case ValueTag.Bool:
    case ValueTag.StringList:
    case ValueTag.List:
    case ValueTag.Map:
    case ValueTag.Opaque:
      return committed({ tag: NumberViewTag.Other });
    case ValueTag.Date:
      // dynamic-only(mechanism PLAN:A3): admission refuses every Date source (`value.date`)
      return failed(FailureTag.Unsupported, "value-kind");
  }
  return assertNever(value);
}

/**
 * The forms of a value where CIB reads a `Date`, or resolves one from a String. It is no `TextView`, although the two
 * agree while no Date is admitted: a site that waits for a moment must answer for an instant, and a site that casts to a
 * String refuses one.
 */
export enum MomentViewTag { Text = "text", Null = "null", Other = "other" }

export type MomentView = { readonly tag: MomentViewTag.Text; readonly value: string } | { readonly tag: MomentViewTag.Null | MomentViewTag.Other };

export function asMoment(value: Value): Result<MomentView> {
  switch (value.tag) {
    case ValueTag.String:
      return committed({ tag: MomentViewTag.Text, value: value.value });
    case ValueTag.Null:
      return committed({ tag: MomentViewTag.Null });
    case ValueTag.Bool:
    case ValueTag.Int:
    case ValueTag.Decimal:
    case ValueTag.Double:
    case ValueTag.StringList:
    case ValueTag.List:
    case ValueTag.Map:
    case ValueTag.Opaque:
      return committed({ tag: MomentViewTag.Other });
    case ValueTag.Date:
      // dynamic-only(mechanism PLAN:A3): admission refuses every Date source (`value.date`)
      return failed(FailureTag.Unsupported, "value-kind");
  }
  return assertNever(value);
}
