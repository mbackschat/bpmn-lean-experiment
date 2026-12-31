/**
 * The program a deployment registers with when its Calls name processes of other deployments (PC-SCOPE-03,
 * docs/kernel/semantics/POPULATION-SEMANTICS-SPEC.md#deployments): its own document's, stamped with the number and the versions the
 * population gives it, and one copy of every process its Calls reach.
 *
 * `assembleProgram` copies every version and leaves the choice to `Kernel.Population.deploy`. Here the choice is made
 * before: the caller of `programWithCalled` hands over the newest registered deployment of each key, and what that one
 * registered with already carries its own choices, made when it was deployed. So nothing is chosen anew further down a chain,
 * and a program grows with what it calls and not with every version ever deployed.
 */
import { callPayload, carriedId, copyOf, fields, headerFields, jsonList, sourceOf, sourceProcess, string, variant } from "./assembly.js";
import type { Copy, Fields } from "./assembly.js";
import { assertNever, compareIds } from "./wire.js";
import type { KernelJson } from "./wire.js";
import { CallBindingKind } from "./work.js";

/**
 * A Call whose process its own document does not declare. `namespace` is `null` where the profile finds a process by its key alone,
 * and `fixed` is the version or tag that the binding writes out, `null` for any other binding and for one a run computes.
 */
export type OpenCall = Readonly<{ element: string; key: string; namespace: string | null; binding: CallBindingKind; fixed: string | null }>;

/** A registered deployment: its number, the version it gave each process of its own document, and the program it registered with. */
export type RegisteredProgram = Readonly<{ deploymentId: number; versions: readonly (readonly [string, number])[]; program: KernelJson }>;

/** Why no registered process may stand for a Call. */
export enum UnboundCause {
  /** No deployment declares the key. */
  Missing = "missing",
  /** The newest deployment that declares the key can no longer be read. An older one is not taken in its place. */
  Lost = "lost",
  /** The Call asks for a version, a tag or its own deployment, and only the newest version is ever chosen. */
  Binding = "binding",
  /** The newest process of the key is in another namespace than the Call names. An older one that fits is not taken in its place. */
  Namespace = "namespace",
  /**
   * The newest process was registered under other profile options. A program has one set, so a copy would run under rules it was
   * not deployed with. A profile keeps its name when its options change, so the options are compared and never the name.
   */
  Options = "options",
  /**
   * A Message of the called process has the id of another Message of the program. A publication that names a Message by its id
   * selects a deployment, whose one document gives an id once; in a program of several it would reach the wrong Message.
   */
  Message = "message",
}

/**
 * Which process waits for a Message that a program holds: one of the deploying document for `null`, else a copy, which the program
 * reaches `through` the processes named, the one that calls it first. `name` is `null` for a name that is no literal.
 */
export type MessageHolder = Readonly<{
  name: string | null;
  process: Readonly<{ key: string; version: number; deploymentId: number }> | null;
  through: readonly string[];
}>;

/**
 * A Call that is bound to nothing, with the deployment that was `found` for it, or with both Messages of one id: the one the program
 * `held` before and the one it `met` behind this Call.
 */
export type UnboundCall =
  | Readonly<{ cause: Exclude<UnboundCause, UnboundCause.Message>; call: OpenCall; found: FoundDeployment | null }>
  | Readonly<{ cause: UnboundCause.Message; call: OpenCall; messageId: string; held: MessageHolder; met: MessageHolder }>;

/** The program, or every process that a Call is not bound to, in the order of the first Call to each. */
export type BoundProgram = Readonly<{ program: KernelJson }> | Readonly<{ unbound: readonly [UnboundCall, ...UnboundCall[]] }>;

/** The registered deployment a Call found, with the version and the namespace of the process it names. */
export type FoundDeployment = Readonly<{ deploymentId: number; version: number; namespace: string | null }>;

/** The name a Call gives its process: under `cibKey` the key alone, which its text is, else a QName. */
type Name = Readonly<{ key: string; namespace: string | null }>;

const resolvesByKey = (program: Fields): boolean => fields(program["options"], "options")["calledElementResolution"] === "cibKey";

/** The name `call` gives its process, `null` for an expression, which names none before it runs. */
function calledName(call: Fields, byKey: boolean): Name | null {
  const [tag, literal] = variant(call["calledElement"], "called element");
  if (byKey) return tag === "literal" ? { key: string(literal["value"], "called element"), namespace: null } : null;
  const qName = call["calledQName"] ?? null;
  if (qName === null) return null;
  const { namespace, localName } = fields(qName, "called QName");
  return { key: string(localName, "called QName"), namespace: namespace as string | null };
}

/** Whether `name` names the process of `definition`, as `Kernel.CallWork.namesDefinition` reads it. */
const names = (name: Name, definition: Fields, byKey: boolean): boolean =>
  name.key === definition["key"] && (byKey || name.namespace === definition["namespace"]);

const bindingOf = (call: Fields): CallBindingKind => variant(call["binding"], "binding")[0] as CallBindingKind;
const fixedBy = (call: Fields): string | null => literalText(variant(call["binding"], "binding")[1]["value"] ?? null);

const processesOf = (program: Fields): Fields[] => jsonList(program["processes"], "processes").map((entry) => fields(entry, "called process"));
const definitionOf = (process: Fields): Fields => fields(process["definition"], "definition");

/** The root process as a definition a Call may name. */
function rootDefinition(program: Fields): Fields {
  const identity = fields(program["identity"], "identity");
  return { key: identity["processId"] ?? null, namespace: identity["namespace"] ?? null };
}

/** The Calls of `program`, one document's, that name none of its own processes, in document order. */
export function openCalls(program: KernelJson): readonly OpenCall[] {
  const own = fields(program, "program");
  const byKey = resolvesByKey(own);
  const declared = [rootDefinition(own), ...processesOf(own).map(definitionOf)];
  return jsonList(own["elements"], "elements").flatMap((element): OpenCall[] => {
    const call = callPayload(element);
    const name = call === null ? null : calledName(call, byKey);
    if (call === null || name === null || declared.some((definition) => names(name, definition, byKey))) return [];
    return [{ element: string(headerFields(element)["id"], "element id"), ...name, binding: bindingOf(call), fixed: fixedBy(call) }];
  });
}

/** What the Call `element` of `program` names, whoever declares it; `null` where the element is no Call or computes the name. */
export function callAt(program: KernelJson, element: string): OpenCall | null {
  const own = fields(program, "program");
  const found = jsonList(own["elements"], "elements").find((each) => headerFields(each)["id"] === element);
  const call = found === undefined ? null : callPayload(found);
  const name = call === null ? null : calledName(call, resolvesByKey(own));
  return call === null || name === null ? null : { element, ...name, binding: bindingOf(call), fixed: fixedBy(call) };
}

/** A process as a program holds it: the version that the deployment `deploymentId` gave it. */
export type ProcessVersion = Readonly<{ key: string; version: number; deploymentId: number }>;

/**
 * A Call with the version it is bound to for good. `element` is the identifier its author wrote. `within` marks one between two
 * processes of one deployment, which no other deployment changes but which can lead to a Call that one does.
 */
export type BoundCall = Readonly<{ caller: ProcessVersion; element: string; called: ProcessVersion; within: boolean }>;

/** Whether a Call with `binding`, whose fixed version or tag is `fixed`, may be bound to `process`, a process it names (`CallBinding.selects`). */
function mayBind(binding: CallBindingKind, fixed: string | null, caller: ProcessVersion, process: ProcessVersion, versionTag: KernelJson): boolean {
  switch (binding) {
    case CallBindingKind.Latest: return process.deploymentId <= caller.deploymentId;
    case CallBindingKind.Deployment: return process.deploymentId === caller.deploymentId;
    case CallBindingKind.Version: return process.deploymentId <= caller.deploymentId && fixed !== null && Number(fixed) === process.version;
    case CallBindingKind.VersionTag: return process.deploymentId <= caller.deploymentId && fixed !== null && fixed === versionTag;
  }
  return assertNever(binding);
}

/**
 * The Calls of a registered program, those of the copies included: each process's in document order, the deployment's own processes
 * first. Where several versions may stand for a Call it is the newest, as `CallBinding.selects` takes it.
 */
export function boundCalls(registered: RegisteredProgram): readonly BoundCall[] {
  const { deploymentId, versions } = registered;
  const program = fields(registered.program, "program");
  const byKey = resolvesByKey(program);
  const rootKey = string(rootDefinition(program)["key"], "key");
  const held = processesOf(program).map((process) => {
    const definition = definitionOf(process);
    const from = (definition["deployment"] ?? deploymentId) as number;
    const key = string(definition["key"], "key");
    return { process, definition, as: { key, version: from === deploymentId ? versionIn(versions, key) : definition["version"] as number, deploymentId: from } };
  });
  const callers = [{ source: sourceProcess(registered, rootKey)!, as: { key: rootKey, version: versionIn(versions, rootKey), deploymentId } },
    ...held.map(({ process, definition, as }) => ({ source: sourceOf(process, definition), as }))];
  return callers.flatMap(({ source, as: caller }) => copyOf(program, source, (id) => id).elements.flatMap((element): BoundCall[] => {
    const call = callPayload(element);
    const name = call === null ? null : calledName(call, byKey);
    if (call === null || name === null) return [];
    const called = held.filter(({ definition, as }) => names(name, definition, byKey) && mayBind(bindingOf(call), fixedBy(call), caller, as, definition["versionTag"] ?? null))
      .reduce<ProcessVersion | null>((newest, { as }) => newest === null || as.deploymentId > newest.deploymentId ? as : newest, null);
    if (called === null) return [];
    return [{ caller, element: string(fields(headerFields(element)["origin"], "origin")["sourceId"], "source id"), called, within: called.deploymentId === caller.deploymentId }];
  }));
}

/** `value` with every object's names in one order: a stored program comes back with its names in another than the reader's. */
function ordered(value: KernelJson): KernelJson {
  if (Array.isArray(value)) return value.map(ordered);
  if (value === null || typeof value !== "object") return value;
  return Object.fromEntries(Object.entries(value).sort(([left], [right]) => compareIds(left, right)).map(([name, entry]) => [name, ordered(entry)]));
}

/** What a program's options decide, in one text. The list of selected relations says where they come from and decides nothing itself. */
function optionsText(program: Fields): string {
  const { relations: _relations, ...options } = fields(program["options"], "options");
  return JSON.stringify(ordered(options));
}

/** The text of a value that the document writes out, `null` for one a run computes. */
function literalText(value: KernelJson): string | null {
  if (typeof value === "string") return value;
  const literal = value === null || typeof value !== "object" || Array.isArray(value) ? undefined : value["literal"];
  return literal === undefined ? null : literalText(fields(literal, "literal")["value"] ?? null);
}

/** Every Message the elements wait for (`Kernel.MessageTrigger`), as its channel's identifiers and its name. */
function awaitedMessages(value: KernelJson): readonly (readonly [string, KernelJson])[] {
  if (value === null || typeof value !== "object") return [];
  if (Array.isArray(value)) return value.flatMap(awaitedMessages);
  const { messageRef, correlation, interfaceRef, operationRef, name } = value;
  return messageRef === undefined || correlation === undefined ? Object.values(value).flatMap(awaitedMessages)
    : typeof messageRef === "string" ? [[JSON.stringify([messageRef, interfaceRef ?? null, operationRef ?? null]), name ?? null]] : [];
}

/** The Messages of a program by their channel, each document's own apart where a Message is its QName and not its name. */
class MessageIds {
  readonly #messages = new Map<string, Readonly<{ message: string; holder: MessageHolder }>>();
  readonly #byName: boolean;

  constructor(program: Fields) {
    this.#byName = fields(program["options"], "options")["messageNames"] === "addresses";
  }

  /** Takes the Messages of `elements`, of a document in `namespace`, and answers the first whose id stands for another one already. */
  taken(elements: KernelJson[], namespace: KernelJson | undefined, by: Omit<MessageHolder, "name">):
    Readonly<{ messageId: string; held: MessageHolder; met: MessageHolder }> | null {
    for (const [channel, name] of awaitedMessages(elements)) {
      const message = JSON.stringify(this.#byName ? name : [namespace, name]);
      const holder = { name: literalText(name), ...by };
      const held = this.#messages.get(channel);
      if (held === undefined) this.#messages.set(channel, { message, holder });
      else if (held.message !== message) return { messageId: (JSON.parse(channel) as [string])[0], held: held.holder, met: holder };
    }
    return null;
  }
}

const versionIn = (versions: RegisteredProgram["versions"], key: string): number => {
  const found = versions.find(([declared]) => declared === key);
  if (found === undefined) throw new TypeError(`assembly: a deployment has no version of ${key}`);
  return found[1];
};

/** A copy a program carries; `by` is the process of the same registered program whose Call it was taken for. */
type Carried = Readonly<{ key: string; deploymentId: number; copy: Copy; by: Carried | null }>;

const throughOf = ({ by }: Carried): string[] => by === null ? [] : [by.key, ...throughOf(by)];

/**
 * The processes of a registered deployment that a Call to its process `key` may reach: this one and those of its own document,
 * renamed and stamped, and those it carries from others, as it carries them. A registered program may carry a process in two
 * versions, each for another caller. A Call to the latest one takes what the kernel binds it to (`CallBinding.selects`): the newest
 * that is not of a later deployment than the calling process. A version it is not bound to would only take room and make this
 * program look like its caller.
 */
function reached(registered: RegisteredProgram, key: string): readonly Carried[] {
  const program = fields(registered.program, "program");
  const { deploymentId, versions } = registered;
  const byKey = resolvesByKey(program);
  const own = (ownKey: string, by: Carried | null): Carried => {
    const source = sourceProcess(registered, ownKey);
    if (source === null) throw new TypeError(`assembly: deployment ${String(deploymentId)} does not declare ${ownKey}`);
    const definition = { ...source.definition, version: versionIn(versions, ownKey) };
    return { key: ownKey, deploymentId, copy: copyOf(program, { ...source, definition }, (id) => carriedId(id, deploymentId)), by };
  };
  const taken: Carried[] = [own(key, null)];
  // `taken` grows while it is walked, so the Calls of what is taken are followed too. Each process is taken once.
  for (const caller of taken) {
    for (const call of caller.copy.elements.map(callPayload)) {
      const name = call === null ? null : calledName(call, byKey);
      if (call === null || name === null) continue;
      const eligible = processesOf(program).map((process) => ({ process, definition: definitionOf(process) }))
        .map((each) => ({ ...each, from: (each.definition["deployment"] ?? deploymentId) as number }))
        .filter(({ definition, from }) => names(name, definition, byKey) && from <= caller.deploymentId);
      const newest = Math.max(...eligible.map(({ from }) => from));
      for (const { process, definition, from } of eligible) {
        if (bindingOf(call) === CallBindingKind.Latest && from !== newest) continue;
        if (taken.some((each) => each.key === name.key && each.deploymentId === from)) continue;
        taken.push(from === deploymentId ? own(name.key, caller)
          : { key: name.key, deploymentId: from, copy: copyOf(program, sourceOf(process, definition), (id) => id), by: caller });
      }
    }
  }
  return taken;
}

/**
 * The program of the deployment that takes number `as.deploymentId` and gives its processes `as.versions`, or the Calls that keep
 * it from one. `called` holds the newest registered deployment of each key its open Calls name (`openCalls`), as far as there
 * is one; a deployment that declares several of them stands there once. `lost` are the keys whose newest deployment cannot be read. A program without an open Call is answered as it is,
 * unstamped. The stamps are those `Kernel.Population.deploy` gives, so the program is right only for a deployment that takes
 * that very number.
 */
export function programWithCalled(own: KernelJson, as: Readonly<Pick<RegisteredProgram, "deploymentId" | "versions">>,
  called: readonly RegisteredProgram[], lost: readonly string[] = []): BoundProgram {
  const program = fields(own, "program");
  const options = optionsText(program);
  const byKey = resolvesByKey(program);
  const carried = new Map<string, Carried>();
  const open = openCalls(own);
  if (open.length === 0) return { program: own };
  // By the process named: another Call to it is bound to nothing for the same reason.
  const unbound = new Map<string, UnboundCall>();
  const messages = new MessageIds(program);
  messages.taken(jsonList(program["elements"], "elements"), rootDefinition(program)["namespace"], { process: null, through: [] });
  for (const call of open) {
    const named = JSON.stringify([call.key, call.namespace, call.binding]);
    if (unbound.has(named)) continue;
    const foundIn = ({ deploymentId, versions, program: declaring }: RegisteredProgram): FoundDeployment => ({ deploymentId, version: versionIn(versions, call.key),
      namespace: (fields(fields(declaring, "program")["identity"], "identity")["namespace"] ?? null) as string | null });
    const none = (cause: Exclude<UnboundCause, UnboundCause.Message>, found: RegisteredProgram | null): void => {
      unbound.set(named, { cause, call, found: found === null ? null : foundIn(found) });
    };
    if (call.binding !== CallBindingKind.Latest) {
      none(UnboundCause.Binding, null);
      continue;
    }
    if (lost.includes(call.key)) {
      none(UnboundCause.Lost, null);
      continue;
    }
    const source = called.filter(({ versions }) => versions.some(([key]) => key === call.key))
      .reduce<RegisteredProgram | null>((newest, each) => newest === null || each.deploymentId > newest.deploymentId ? each : newest, null);
    if (source === null) {
      none(UnboundCause.Missing, null);
      continue;
    }
    const target = fields(source.program, "program");
    const cause = !byKey && fields(target["identity"], "identity")["namespace"] !== call.namespace ? UnboundCause.Namespace
      : optionsText(target) !== options ? UnboundCause.Options : null;
    if (cause !== null) {
      none(cause, source);
      continue;
    }
    for (const each of reached(source, call.key)) {
      const id = JSON.stringify([each.key, each.deploymentId]);
      if (carried.has(id)) continue;
      carried.set(id, each);
      const { namespace, version } = definitionOf(fields(each.copy.process, "called process"));
      const clash = messages.taken(each.copy.elements, namespace,
        { process: { key: each.key, version: version as number, deploymentId: each.deploymentId }, through: throughOf(each) });
      if (clash !== null) {
        unbound.set(named, { cause: UnboundCause.Message, call, ...clash });
        break;
      }
    }
  }
  const [first, ...rest] = unbound.values();
  if (first !== undefined) return { unbound: [first, ...rest] };
  const copies = [...carried.values()].sort((left, right) => compareIds(left.key, right.key) || left.deploymentId - right.deploymentId)
    .map(({ copy }) => copy);
  const { deploymentId, versions } = as;
  const stamped = processesOf(program).map((process) => {
    const definition = definitionOf(process);
    return { ...process, definition: { ...definition, deployment: deploymentId, version: versionIn(versions, string(definition["key"], "key")) } };
  });
  return { program: {
    ...program,
    identity: { ...fields(program["identity"], "identity"), deployment: deploymentId },
    decisionResources: jsonList(program["decisionResources"], "decision resources").map((entry) => ({ ...fields(entry, "decision resource"), deployment: deploymentId })),
    elements: [...jsonList(program["elements"], "elements"), ...copies.flatMap((copy) => copy.elements)],
    flows: [...jsonList(program["flows"], "flows"), ...copies.flatMap((copy) => copy.flows)],
    processes: [...stamped, ...copies.map((copy) => copy.process)],
  } };
}
