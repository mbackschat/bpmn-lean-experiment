/**
 * What a step asks its host to evaluate inside the reaching command's transaction, and the answers an input carries back,
 * transcribed from `Kernel/State/Request.lean`. Part of `state.ts`, which re-exports it.
 */
import { NullTypeTag, assertNever, carrierOf, valueNullType, type NullType, type Value, ValueTag } from "../il/types.js";

/** A name and its value, as `wait.ts`'s `Binding`, restated so this module adds no importer to that one. */
type Binding = readonly [string, Value];

/** Equality of two null types, the Integer class included. */
function nullTypesIdentical(left: NullType, right: NullType): boolean {
  switch (left.tag) {
    case NullTypeTag.Int:
      return right.tag === NullTypeTag.Int && right.carrier === left.carrier;
    case NullTypeTag.Untyped:
    case NullTypeTag.Boolean:
    case NullTypeTag.Double:
    case NullTypeTag.String:
    case NullTypeTag.Date:
      return right.tag === left.tag;
  }
  return assertNever(left);
}

/**
 * Structural equality of values, the key equality of a script request's bindings (Lean's `Value.identical`): kind, then
 * structure, entry order included, and a double by its bits.
 */
export function valueIdentical(left: Value, right: Value): boolean {
  switch (left.tag) {
    case ValueTag.Null:
      return right.tag === left.tag && nullTypesIdentical(valueNullType(left), valueNullType(right));
    case ValueTag.Bool:
      return right.tag === left.tag && right.value === left.value;
    case ValueTag.Int:
      return right.tag === left.tag && right.value === left.value && carrierOf(right) === carrierOf(left);
    case ValueTag.Decimal:
      return right.tag === left.tag && right.coefficient === left.coefficient && right.scale === left.scale;
    case ValueTag.Double:
      return right.tag === left.tag && right.bits === left.bits;
    case ValueTag.Date:
      return right.tag === left.tag && right.epochMs === left.epochMs;
    case ValueTag.String:
      return right.tag === left.tag && right.value === left.value;
    case ValueTag.StringList:
      return right.tag === left.tag && right.items.length === left.items.length && left.items.every((item, index) => item === right.items[index]);
    case ValueTag.List:
      return right.tag === left.tag && right.items.length === left.items.length &&
        left.items.every((item, index) => valueIdentical(item, right.items[index]!));
    case ValueTag.Map:
      return right.tag === left.tag && bindingsIdentical(left.entries, right.entries);
  }
  return assertNever(left);
}

/** `valueIdentical` entry by entry, names and order included (Lean's `Value.identicalBindings`). */
function bindingsIdentical(left: readonly Binding[], right: readonly Binding[]): boolean {
  return left.length === right.length &&
    left.every(([name, value], index) => name === right[index]![0] && valueIdentical(value, right[index]![1]));
}

/**
 * A script a step asks its host to evaluate: its format, its inline source and the read-only bindings it sees, each
 * visible name once, its nearest owner's, in name order. The three are its key.
 */
export interface ScriptRequest {
  readonly format: string;
  readonly source: string;
  readonly bindings: readonly Binding[];
}

/** Whether two requests ask the same (Lean's `ScriptRequest.sameKey`). */
export function sameKey(left: ScriptRequest, right: ScriptRequest): boolean {
  return left.format === right.format && left.source === right.source && bindingsIdentical(left.bindings, right.bindings);
}

export enum HostRequestTag { Script = "script" }

/**
 * Guarded type: what a step asks its host to evaluate before it can commit. A request is never an outcome: a host answers
 * it and runs the input again, and one that reaches a recorder is a harness failure (`recorded`).
 */
export type HostRequest = { readonly tag: HostRequestTag.Script; readonly payload: ScriptRequest };

export enum HostAnswerTag { Value = "value", Thrown = "thrown", Unsupported = "unsupported" }

/**
 * The host's answer to a script request: the value it completed with, inside the Script value domain, `undefined`
 * answered as `null`; the message it threw; or `unsupported` with the code of what the profile cannot represent.
 */
export type HostAnswer =
  | { readonly tag: HostAnswerTag.Value; readonly result: Value }
  | { readonly tag: HostAnswerTag.Thrown; readonly message: string }
  | { readonly tag: HostAnswerTag.Unsupported; readonly code: string };

/** The answers an input carries, each with the request it answers, at most one per key, which the stimulus decoder checks. */
export type Answers = readonly (readonly [ScriptRequest, HostAnswer])[];

/** The answer `answers` holds for `request`, if any (Lean's `Answers.answerTo`). */
export function answerTo(answers: Answers, request: ScriptRequest): HostAnswer | null {
  return answers.find(([asked]) => sameKey(asked, request))?.[1] ?? null;
}
