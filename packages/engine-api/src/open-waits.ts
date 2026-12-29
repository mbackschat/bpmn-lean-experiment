/**
 * Reading the open waits of the kernel's canonical state observation against its published contract
 * (`canonical-result.schema.json`). A User Task and an incident are read whole, every member and every value, before
 * anything is decided about them, so that damage never passes for a fact a caller merely cannot show. Of the other waits,
 * which no caller here shows, the envelope and the form are read: one whose form is not known could be a task.
 *
 * `test/open-waits.test.ts` holds this reader to the schema.
 */
import { engineOccurrenceRoles, type EngineBinding, type EngineOccurrenceId, type EngineValue } from "./common.js";

/** What the engine published of an instance does not follow its contract. The message names the place, never a value. */
export class EngineObservationIntegrityError extends TypeError {
  override readonly name = "EngineObservationIntegrityError";
}

export type EngineCalledDefinition = Readonly<{
  key: string;
  version: number | null;
  versionTag: string | null;
  deployment: number | null;
  tenant: string | null;
  sourceSha256: string | null;
}>;

type CommandWait<Detail> = Readonly<{
  id: EngineOccurrenceId;
  definition: EngineCalledDefinition | null;
  input: "command";
  detail: Detail;
}>;

export type EngineUserTaskDetail = Readonly<{
  kind: "userTask";
  name: string | null;
  description?: string;
  assignee: string | null;
  candidateUsers: readonly string[];
  candidateGroups: readonly string[];
  formKey: string | null;
  formFields: readonly Readonly<{ key: string; type: string }>[];
  dueDate: string | null;
  followUpDate: string | null;
  priority: string | null;
  inputs: readonly EngineBinding[];
  owner?: string;
  delegationState?: "pending" | "resolved";
  locals?: readonly EngineBinding[];
}>;

export type EngineIncidentEffect = Readonly<{
  protocol: string;
  operation: string;
  arguments: readonly EngineBinding[];
  failures: number;
  send: Readonly<{ recipient: string | null; correlation: readonly EngineBinding[] }> | null;
}>;

export type EngineIncidentJob = Readonly<{ phase: string; flow: string | null; dueMs: number }>;

export type EngineIncidentTimer = Readonly<{
  deadlineMs: number;
  recurrence: Readonly<{ periodMs: number | null; cron: string | null; remaining: number | null }> | null;
}>;

/** An incident names its subject by exactly one member. */
export type EngineIncidentDetail =
  & Readonly<{ kind: "incident"; generation: number; cancellable: boolean; cause?: string }>
  & (
    | Readonly<{ effect: EngineIncidentEffect; job?: undefined; timer?: undefined }>
    | Readonly<{ effect?: undefined; job: EngineIncidentJob; timer?: undefined }>
    | Readonly<{ effect?: undefined; job?: undefined; timer: EngineIncidentTimer }>
  );

export type EngineUserTaskWait = CommandWait<EngineUserTaskDetail>;
export type EngineIncidentWait = CommandWait<EngineIncidentDetail>;

/** The kernel's names of an instance's status (`Kernel.InstanceStatus.statusName`). */
export const instanceStatuses = ["running", "completed", "cancelled", "failed", "terminated"] as const;

export type EngineInstanceStatus = (typeof instanceStatuses)[number];

export type EngineObservedWaits = Readonly<{
  status: EngineInstanceStatus;
  userTasks: readonly EngineUserTaskWait[];
  incidents: readonly EngineIncidentWait[];
}>;

/** Answers the value it read, or throws `EngineObservationIntegrityError` naming `path`. */
type Reader<Value> = (json: unknown, path: string) => Value;
type Readers = Readonly<Record<string, Reader<unknown>>>;
type Read<Table extends Readers> = { readonly [Key in keyof Table]: ReturnType<Table[Key]> };

function damage(path: string, expected: string): never {
  throw new EngineObservationIntegrityError(`the engine's observation is damaged: ${path} is not ${expected}`);
}

function object(json: unknown, path: string): Readonly<Record<string, unknown>> {
  return typeof json === "object" && json !== null && !Array.isArray(json) ? json as Record<string, unknown> : damage(path, "an object");
}

/** An object with every `required` member, any of the `optional` ones and no other. */
function record<Required extends Readers, Optional extends Readers = {}>(
  required: Required, optional?: Optional,
): Reader<Read<Required> & Partial<Read<Optional>>> {
  const readers = new Map<string, Reader<unknown>>(Object.entries({ ...required, ...optional }));
  return (json, path) => {
    const value = object(json, path);
    for (const key of Object.keys(required)) if (!Object.hasOwn(value, key)) damage(`${path}.${key}`, "present");
    return Object.fromEntries(Object.entries(value).map(([key, member]) => {
      const reader = readers.get(key) ?? damage(path, "free of members its contract does not name");
      return [key, reader(member, `${path}.${key}`)];
    })) as Read<Required> & Partial<Read<Optional>>;
  };
}

function list<Item>(item: Reader<Item>, atMost = Infinity): Reader<readonly Item[]> {
  return (json, path) => {
    if (!Array.isArray(json) || json.length > atMost) return damage(path, "a list of the published length");
    return json.map((each: unknown, index) => item(each, `${path}[${String(index)}]`));
  };
}

function nullable<Value>(value: Reader<Value>): Reader<Value | null> {
  return (json, path) => json === null ? null : value(json, path);
}

function oneOf<const Choice extends string>(choices: readonly Choice[]): Reader<Choice> {
  return (json, path) => choices.find((choice) => choice === json) ?? damage(path, "one of its published names");
}

function integer(least: number, most = Number.MAX_SAFE_INTEGER): Reader<number> {
  return (json, path) => typeof json === "number" && Number.isInteger(json) && json >= least && json <= most
    ? json : damage(path, "an integer of its published range");
}

/** A string matching `pattern` of at most `atMost` characters, counted as the schema does, by code point. */
function text(pattern = /^/u, atMost = Infinity): Reader<string> {
  return (json, path) => typeof json === "string" && pattern.test(json) && (json.length <= atMost || [...json].length <= atMost)
    ? json : damage(path, "a string of its published form");
}

const anyText = text();
const name = text(/^[^]/u);
const flag: Reader<boolean> = (json, path) => typeof json === "boolean" ? json : damage(path, "a boolean");
const count = integer(0);
const positive = integer(1);
const canonicalInteger = /^(?:0|-?[1-9][0-9]*)$/u;

/** The published forms of a value by kind (`scenario.schema.json#/$defs/variableValue`), and inside a List or Map. */
const longest = 1_024;
const most = 32;
const carrier = oneOf(["integer", "long", "short"]);
const kind = anyText;
const carrierRanges: ReadonlyMap<unknown, Reader<number>> = new Map([
  ["integer", integer(-2_147_483_648, 2_147_483_647)], ["short", integer(-32_768, 32_767)],
]);
const nestedValues: Readers = {
  boolean: record({ kind, value: flag }),
  integer: (json, path) => {
    const read = record({ kind, value: integer(-Number.MAX_SAFE_INTEGER) }, { carrier })(json, path);
    carrierRanges.get(read.carrier)?.(read.value, `${path}.value`);
    return read;
  },
  string: record({ kind, value: text(/^/u, longest) }),
  null: (json, path) => {
    const read = record({ kind }, { type: oneOf(["boolean", "integer", "double", "string", "date"]), carrier })(json, path);
    return read.carrier !== undefined && read.type !== "integer" ? damage(`${path}.type`, "the type its carrier belongs to") : read;
  },
  decimal: (json, path) => {
    const read = record({ kind, coefficient: text(canonicalInteger, 20), scale: integer(0, 6) })(json, path);
    return read.scale > 0 && read.coefficient.endsWith("0") ? damage(path, "a decimal in its shortest form") : read;
  },
  double: record({ kind, bits: text(/^(?:0|[1-9][0-9]*)$/u, 20) }),
  date: record({ kind, epochMs: text(canonicalInteger, 20) }),
  list: record({ kind, value: list((json, path) => valueOf(nestedValues)(json, path), most) }),
  map: record({ kind, value: list(record({ name: text(/^/u, longest), value: (json, path) => valueOf(nestedValues)(json, path) }), most) }),
  opaque: record({ kind, type: oneOf(["file", "bytes", "json", "xml"]), digest: anyText, size: count }),
};
const values: Readers = {
  ...nestedValues,
  string: record({ kind, value: anyText }),
  stringList: record({ kind, value: list(text(/^/u, longest), most) }),
};

function valueOf(forms: Readers): Reader<EngineValue> {
  return (json, path) => {
    const named = object(json, path)["kind"];
    const form = typeof named === "string" && Object.hasOwn(forms, named) ? forms[named] : undefined;
    return (form ?? damage(`${path}.kind`, "a published kind of value"))(json, path) as EngineValue;
  };
}

const bindings: Reader<readonly EngineBinding[]> = list(record({ name, value: valueOf(values) }));

const occurrence: Reader<EngineOccurrenceId> = record(
  { processInstanceId: name, elementId: name, activation: positive }, { role: oneOf(engineOccurrenceRoles) },
);

const calledDefinition: Reader<EngineCalledDefinition> = record({
  key: name, version: nullable(positive), versionTag: nullable(anyText), deployment: nullable(count), tenant: nullable(anyText),
  sourceSha256: nullable(text(/^[0-9a-f]{64}$/u)),
});

const userTaskDetail: Reader<EngineUserTaskDetail> = record({
  kind: oneOf(["userTask"]),
  name: nullable(anyText),
  assignee: nullable(anyText),
  candidateUsers: list(name),
  candidateGroups: list(name),
  formKey: nullable(anyText),
  formFields: list(record({ key: name, type: name })),
  dueDate: nullable(anyText),
  followUpDate: nullable(anyText),
  priority: nullable(text(canonicalInteger, 11)),
  inputs: bindings,
}, { description: anyText, owner: anyText, delegationState: oneOf(["pending", "resolved"]), locals: bindings });

const incidentJob: Reader<EngineIncidentJob> = (json, path) => {
  const read = record({
    phase: oneOf(["before", "after", "finish", "instance", "instanceAfter", "delivery"]), flow: nullable(name), dueMs: count,
  })(json, path);
  return (read.phase === "after") === (read.flow !== null) ? read : damage(`${path}.flow`, "the flow of its phase");
};

const incidentCommon = { kind: oneOf(["incident"]), generation: positive, cancellable: flag };
const cause = { cause: anyText };
const effectIncident = record({
  ...incidentCommon,
  effect: record({
    protocol: name, operation: name, arguments: bindings, failures: count,
    send: nullable(record({ recipient: nullable(anyText), correlation: bindings })),
  }),
}, cause);
const jobIncident = record({ ...incidentCommon, job: incidentJob }, cause);
const timerIncident = record({
  ...incidentCommon,
  timer: record({
    deadlineMs: count,
    recurrence: nullable(record({ periodMs: nullable(positive), cron: nullable(anyText), remaining: nullable(count) })),
  }),
}, cause);

/** A second subject beside the one read is a member that subject's form does not name. */
const incidentDetail: Reader<EngineIncidentDetail> = (json, path) => {
  const detail = object(json, path);
  if (Object.hasOwn(detail, "effect")) return effectIncident(json, path);
  return Object.hasOwn(detail, "job") ? jobIncident(json, path) : timerIncident(json, path);
};

/** The input that closes a wait of each form no caller here shows; `null` where a variable write does. */
const otherForms: ReadonlyMap<unknown, string | null> = new Map([
  ["message", "deliver"], ["signal", "deliver"], ["conditional", null], ["timer", "timerFire"], ["effect", "effectResult"], ["job", "timerFire"],
]);

const commandWait = <Detail>(detail: Reader<Detail>): Reader<CommandWait<Detail>> =>
  record({ id: occurrence, definition: nullable(calledDefinition), input: oneOf(["command"]), detail });
const userTaskWait = commandWait(userTaskDetail);
const incidentWait = commandWait(incidentDetail);
const otherWait = record({
  id: occurrence, definition: nullable(calledDefinition), input: nullable(anyText), detail: object,
});

const scopeName = record({ processInstanceId: name, role: name }, { elementId: name, activation: positive });

/**
 * The variables at the top level of one process instance in the state observation `json`: of the instance that was started,
 * or of the one it called that `calledInstanceId` names. A Sub-Process's, a repetition's and a step's own variables are not
 * among them. The engine publishes a scope only while it holds a variable, so a called instance without a scope has none.
 * Only a task's detail shows any, so only it reads them.
 */
export function engineVariables(json: unknown, calledInstanceId: string | null): readonly EngineBinding[] {
  const state = object(json, "state");
  if (calledInstanceId === null) return bindings(state["variables"], "variables");
  for (const [index, scope] of list(object)(state["scopes"], "scopes").entries()) {
    const path = `scopes[${String(index)}]`;
    const { processInstanceId, role } = scopeName(scope["scope"], `${path}.scope`);
    if (role === "processInstance" && processInstanceId === calledInstanceId) return bindings(scope["variables"], `${path}.variables`);
  }
  return [];
}

/** The status and the open User Tasks and incidents of the state observation `json`. */
export function engineObservation(json: unknown): EngineObservedWaits {
  const state = object(json, "state");
  const status = oneOf(instanceStatuses)(state["status"], "status");
  const userTasks: EngineUserTaskWait[] = [];
  const incidents: EngineIncidentWait[] = [];
  for (const [index, wait] of list((each) => each)(state["openWaits"], "openWaits").entries()) {
    const path = `openWaits[${String(index)}]`;
    const form = object(object(wait, path)["detail"], `${path}.detail`)["kind"];
    if (form === "userTask") userTasks.push(userTaskWait(wait, path));
    else if (form === "incident") incidents.push(incidentWait(wait, path));
    else {
      const closes = otherForms.get(form);
      if (closes === undefined) damage(`${path}.detail.kind`, "a published form of a wait");
      if (otherWait(wait, path).input !== closes) damage(`${path}.input`, "the input of its form");
    }
  }
  return { status, userTasks, incidents };
}
