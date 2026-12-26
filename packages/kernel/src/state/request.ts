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
    case ValueTag.Opaque:
      return right.tag === left.tag && right.value.type === left.value.type && right.value.digest === left.value.digest &&
        right.value.size === left.value.size;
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

/**
 * The point a listener runs at (Lean's `ListenerEvent`): an element's or process's start, its end, cancelled when a
 * removal ends it (CIB's `execution.isCanceled()`), or a Sequence Flow's take.
 */
export enum ListenerEvent { Start = "start", End = "end", CancelledEnd = "cancelledEnd", Take = "take" }

/**
 * An execution listener with a handler that a step asks its host to run (Lean's `ListenerRequest`): the `position`th of
 * the `event` listeners of `holder`, the element, Sequence Flow or process whose list holds it. `key` is the opaque
 * canonical encoding of the occurrence or instance it runs for, its event and its position: the host only echoes it, and
 * the kernel matches an answer by equality with the key it computes again, so a key is valid only with its input and
 * never reaches an observation. `bindings` are the variables it sees, as a script request's.
 */
export interface ListenerRequest {
  readonly key: string;
  readonly holder: string;
  readonly event: ListenerEvent;
  readonly position: number;
  readonly bindings: readonly Binding[];
}

export enum HostRequestTag { Script = "script", Listener = "listener" }

/**
 * Guarded type: what a step asks its host to evaluate before it can commit. A request is never an outcome: a host answers
 * it and runs the input again, and one that reaches a recorder is a harness failure (`recorded`).
 */
export type HostRequest =
  | { readonly tag: HostRequestTag.Script; readonly payload: ScriptRequest }
  | { readonly tag: HostRequestTag.Listener; readonly payload: ListenerRequest };

export enum HostAnswerTag { Value = "value", Thrown = "thrown", Unsupported = "unsupported" }

/**
 * The host's answer to a script request: the value it completed with, inside the Script value domain, `undefined`
 * answered as `null`; the message it threw; or `unsupported` with the code of what the profile cannot represent.
 */
export type HostAnswer =
  | { readonly tag: HostAnswerTag.Value; readonly result: Value }
  | { readonly tag: HostAnswerTag.Thrown; readonly message: string }
  | { readonly tag: HostAnswerTag.Unsupported; readonly code: string };

export enum VariableOpTag {
  Set = "set",
  SetLocal = "setLocal",
  Remove = "remove",
  RemoveLocal = "removeLocal",
  SetIn = "setIn",
}

/**
 * Guarded type, Lean's `VariableOp`: `feature/data.ts`'s `applyOp` owns matching on it. One variable operation a host-run
 * script or listener made through CIB's `execution` (R-48, R-67), in the order it made them; the site decides where
 * "outward" starts and which scope occurrence is its own (`applyOps`). `setVariables` and `removeVariables` are one
 * operation per entry, in CIB's order (`AbstractVariableScope.java:262-315`); `setIn` is `setVariable(name, value,
 * activityId)`, refused at run time (`script-write-target-activity`).
 */
export type VariableOp =
  | { readonly tag: VariableOpTag.Set; readonly name: string; readonly value: Value }
  | { readonly tag: VariableOpTag.SetLocal; readonly name: string; readonly value: Value }
  | { readonly tag: VariableOpTag.Remove; readonly name: string }
  | { readonly tag: VariableOpTag.RemoveLocal; readonly name: string }
  | { readonly tag: VariableOpTag.SetIn; readonly name: string; readonly value: Value; readonly activity: string };

export enum ListenerAnswerTag { Ran = "ran", Raised = "raised", Thrown = "thrown", Unsupported = "unsupported" }

/**
 * The host's answer to a listener request (Lean's `ListenerAnswer`): it ran, with the variable operations it made in
 * order; it threw a BPMN error with `code` and its optional `message` after its `operations`; it threw anything else,
 * with its message; or `unsupported` with the code of what the profile cannot represent.
 */
export type ListenerAnswer =
  | { readonly tag: ListenerAnswerTag.Ran; readonly operations: readonly VariableOp[] }
  | {
      readonly tag: ListenerAnswerTag.Raised;
      readonly code: string;
      readonly message: string | null;
      readonly operations: readonly VariableOp[];
    }
  | { readonly tag: ListenerAnswerTag.Thrown; readonly message: string }
  | { readonly tag: ListenerAnswerTag.Unsupported; readonly code: string };

export enum AnswerTag { Script = "script", Listener = "listener" }

/** One answer an input carries, with the request it answers (Lean's `Answer`). */
export type Answer =
  | { readonly tag: AnswerTag.Script; readonly request: ScriptRequest; readonly answer: HostAnswer }
  | { readonly tag: AnswerTag.Listener; readonly request: ListenerRequest; readonly answer: ListenerAnswer };

/**
 * The answers an input carries, each with the request it answers, at most one per key (`sameKey`, a listener request's
 * `key`), which the stimulus decoder checks.
 */
export type Answers = readonly Answer[];

/** The answers to script requests, in order (Lean's `Answers.scripts`). */
export function scriptAnswers(answers: Answers): readonly (readonly [ScriptRequest, HostAnswer])[] {
  return answers.flatMap((entry) => entry.tag === AnswerTag.Script ? [[entry.request, entry.answer] as const] : []);
}

/** The answer `answers` holds for `request`, if any (Lean's `Answers.answerTo`). */
export function answerTo(answers: Answers, request: ScriptRequest): HostAnswer | null {
  return scriptAnswers(answers).find(([asked]) => sameKey(asked, request))?.[1] ?? null;
}

/** The answers to listener requests, in order (Lean's `Answers.listeners`). */
export function listenerAnswers(answers: Answers): readonly (readonly [ListenerRequest, ListenerAnswer])[] {
  return answers.flatMap((entry) => entry.tag === AnswerTag.Listener ? [[entry.request, entry.answer] as const] : []);
}

/** The answer `answers` holds for the listener request whose key is `key`, if any (Lean's `Answers.listenerAnswer`). */
export function listenerAnswer(answers: Answers, key: string): ListenerAnswer | null {
  return listenerAnswers(answers).find(([asked]) => asked.key === key)?.[1] ?? null;
}
