/**
 * Every expression an element carries is one a unit may evaluate, and a sibling branch that writes a name it reads is a
 * race only where the element's read accounts name it (`footprint`, `heldReads`). The sites are found by walking the
 * element's codec (`elementFields`), so a new field with an expression is held to this test without being listed.
 * Outside elements only a Sequence Flow's condition and a process's priorities are expressions.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { ShapeTag, elementFields, elementReads } from "./lean-paired.ts";
import type { Shape } from "@bpmn-lean/kernel/testing";

import { base, variable, withOptions } from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

/** The name every probe expression reads. */
const probe = "probed";

type Site = Readonly<{ path: readonly string[]; json: unknown }>;

const record = (fields: readonly (readonly [string, Shape])[]): Json =>
  Object.fromEntries(fields.map(([key, shape]) => [key, smallest(shape)]));

/** The smallest JSON a codec of `shape` accepts. */
function smallest(shape: Shape): unknown {
  switch (shape.tag) {
    case ShapeTag.Leaf: return shape.sample;
    case ShapeTag.List: return [];
    case ShapeTag.Option: return null;
    case ShapeTag.Pair: return [smallest(shape.first), smallest(shape.second)];
    case ShapeTag.Struct: return record(shape.fields);
    case ShapeTag.Inductive: {
      const [tag, fields] = shape.constructors[0]!;
      return fields.length === 0 ? tag : { [tag]: record(fields) };
    }
  }
}

/** Each place under `shape` that holds an expression, with the smallest JSON around a probe there. */
function sites(shape: Shape): Site[] {
  const within = (owner: string, fields: readonly (readonly [string, Shape])[]): Site[] =>
    fields.flatMap(([key, inner]) => sites(inner).map(({ path, json }) =>
      ({ path: [`${owner}.${key}`, ...path], json: { ...record(fields), [key]: json } })));
  switch (shape.tag) {
    case ShapeTag.Leaf: return [];
    case ShapeTag.List: return sites(shape.item).map(({ path, json }) => ({ path, json: [json] }));
    case ShapeTag.Option: return sites(shape.item);
    case ShapeTag.Pair: return [
      ...sites(shape.first).map(({ path, json }) => ({ path, json: [json, smallest(shape.second)] })),
      ...sites(shape.second).map(({ path, json }) => ({ path, json: [smallest(shape.first), json] })),
    ];
    case ShapeTag.Struct: return within(shape.name, shape.fields);
    case ShapeTag.Inductive: return shape.name === "Expression" ? [{ path: [], json: variable(probe) }]
      : shape.constructors.flatMap(([tag, fields]) =>
        within(`${shape.name}.${tag}`, fields).map(({ path, json }) => ({ path, json: { [tag]: json } })));
  }
}

/**
 * The fields whose expression no account names, each with why no unit of a closure evaluates it. A refusal alone is no
 * reason: a change that makes the kernel evaluate a field, admitted or not, takes it out of this list and into an
 * account.
 */
const unread: Readonly<Record<string, string>> = {
  "CallBinding.version.value": "a version binding resolves from its literal text (`programCalledProcessFor`)",
  "CallBinding.versionTag.value": "a version tag binding resolves from its literal text (`programCalledProcessFor`)",
  "CallWork.calledElement": "a Call starts a process by its literal key (`feature/work/call.ts#calledProcess`)",
  "CallWork.outputs": "read in the called instance as it ends, where no branch of the caller writes",
  "CallWork.tenant": "no called process is resolved by tenant (`work.call.tenant`)",
  "CorrelationCriterion.value": "evaluated by the delivery that correlates, an input of its own and no unit of a closure",
  "DeclaredImplementation.topic": "published from its literal text (`work.service.topicExpression`)",
  "ErrorThrow.message": "thrown from its literal text (`feature/propagation/throws.ts`)",
  "Boundary.envelope": "no begin or end of a boundary evaluates a mapping",
  "EventEnvelope.outputs": "no end of an Event, Gateway or start evaluates a mapping",
  "EventPayload.alternativeThrows": "a throw runs its first definition alone",
  "ExternalErrorDefinition.expression": "evaluated by the worker's report that resolves the task, an input of its own and no unit of a closure (`feature/work.ts#definedError`)",
  "MessageThrow.connector": "no unit invokes a connector (`throw.message.connector`, CIB-LIM-0186)",
  "FormMetadata.key": "published from its literal text (`feature/work.ts#userTaskDetail`)",
  "GatewayPayload.envelope": "no begin or end of a Gateway evaluates a mapping",
  "MessageThrow.payload": "a Message throw opens its effect without arguments (`throw.message.payload`)",
  "Priorities.job": "no unit evaluates a priority (CIB-LIM-0173)",
  "Priorities.task": "no unit evaluates a priority (CIB-LIM-0173)",
  "ReceiveWork.message": "a Receive Task waits on its channel and evaluates no name",
  "SendWork.connector": "no unit invokes a connector (`work.service.connector`, CIB-LIM-0186)",
  "SendWork.recipient": "no unit runs a Send Task (`work.send`)",
  "ServiceWork.connector": "no unit invokes a connector (`work.service.connector`, CIB-LIM-0186)",
  "StandardLoop.loopCondition": "no unit runs a Standard Loop (`activity.standardLoop`)",
  "StartPayload.envelope": "no begin or end of a start evaluates a mapping",
  "Subscription.alternatives": "a subscription opens its first definition alone",
  "Subscription.outputs": "a Message's outputs name its payload item, not a variable (`feature/subscriptions/delivery.ts#payloadBindings`)",
};

test("an element's read accounts name every expression it carries", () => {
  const found = sites(elementFields());
  assert.ok(found.length > 50, `the walk found ${found.length} sites`);
  const program = withOptions(base(), { taskDescription: "published" });
  const accounts = elementReads({ ...program, elements: found.map(({ json }) => json), flows: [] });
  const missed = found.filter((_, index) => {
    const { run, held } = accounts[index]!;
    return ![run, held].some((reads) => reads.all || reads.names.includes(probe));
  }).map(({ path }) => path);
  const excused = (path: readonly string[]): boolean => path.some((field) => Object.hasOwn(unread, field));
  assert.deepEqual(missed.filter((path) => !excused(path)).map((path) => path.join(" > ")), []);
  assert.deepEqual(Object.keys(unread).filter((field) => !missed.some((path) => path.includes(field))), [],
    "an excuse whose field every account names, or no element has, is stale");
});
