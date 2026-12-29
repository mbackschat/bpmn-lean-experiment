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
import { compareIds } from "./wire.js";
import type { KernelJson } from "./wire.js";
import { CallBindingKind } from "./work.js";

/** A Call whose process its own document does not declare. `namespace` is `null` where the profile finds a process by its key alone. */
export type OpenCall = Readonly<{ element: string; key: string; namespace: string | null; binding: CallBindingKind }>;

/** A registered deployment: its number, the version it gave each process of its own document, and the program it registered with. */
export type RegisteredProgram = Readonly<{ deploymentId: number; versions: readonly (readonly [string, number])[]; program: KernelJson }>;

/** Why no registered process may stand for a Call. */
export enum UnboundCause {
  /** No deployment declares the key. */
  Missing = "missing",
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

/** The program, or the first Call in document order that is bound to nothing, with the deployment that was `found` for it. */
export type BoundProgram =
  | Readonly<{ program: KernelJson }>
  | Readonly<{ unbound: Exclude<UnboundCause, UnboundCause.Message>; call: OpenCall; found: FoundDeployment | null }>
  | Readonly<{ unbound: UnboundCause.Message; call: OpenCall; found: FoundDeployment; messageId: string }>;

/** The registered deployment a Call found, with the version of the process it names. */
export type FoundDeployment = Readonly<{ deploymentId: number; version: number }>;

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
    return [{ element: string(headerFields(element)["id"], "element id"), ...name, binding: bindingOf(call) }];
  });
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

/** Every Message the elements wait for (`Kernel.MessageTrigger`), as its channel's identifiers and the text of its name. */
function awaitedMessages(value: KernelJson): readonly (readonly [string, string])[] {
  if (value === null || typeof value !== "object") return [];
  if (Array.isArray(value)) return value.flatMap(awaitedMessages);
  const { messageRef, correlation, interfaceRef, operationRef, name } = value;
  return messageRef === undefined || correlation === undefined ? Object.values(value).flatMap(awaitedMessages)
    : typeof messageRef === "string" ? [[JSON.stringify([messageRef, interfaceRef ?? null, operationRef ?? null]), JSON.stringify(name)]] : [];
}

/** The Messages of a program by their channel, each document's own apart where a Message is its QName and not its name. */
class MessageIds {
  readonly #messages = new Map<string, string>();
  readonly #byName: boolean;

  constructor(program: Fields) {
    this.#byName = fields(program["options"], "options")["messageNames"] === "addresses";
  }

  /** Takes the Messages of `elements`, of a document in `namespace`, and answers the id of the first that stands for another one already. */
  taken(elements: KernelJson[], namespace: KernelJson | undefined): string | null {
    for (const [channel, name] of awaitedMessages(elements)) {
      const message = this.#byName ? name : JSON.stringify([namespace, name]);
      if ((this.#messages.get(channel) ?? message) !== message) return (JSON.parse(channel) as [string])[0];
      this.#messages.set(channel, message);
    }
    return null;
  }
}

const versionIn = (versions: RegisteredProgram["versions"], key: string): number => {
  const found = versions.find(([declared]) => declared === key);
  if (found === undefined) throw new TypeError(`assembly: a deployment has no version of ${key}`);
  return found[1];
};

type Carried = Readonly<{ key: string; deploymentId: number; copy: Copy }>;

/**
 * The processes of a registered deployment that a Call to its process `key` may reach: this one and those of its own document,
 * renamed and stamped, and those it carries from others, as it carries them.
 */
function reached(registered: RegisteredProgram, key: string): readonly Carried[] {
  const program = fields(registered.program, "program");
  const { deploymentId, versions } = registered;
  const byKey = resolvesByKey(program);
  const own = (ownKey: string): Carried => {
    const source = sourceProcess(registered, ownKey);
    if (source === null) throw new TypeError(`assembly: deployment ${String(deploymentId)} does not declare ${ownKey}`);
    const definition = { ...source.definition, version: versionIn(versions, ownKey) };
    return { key: ownKey, deploymentId, copy: copyOf(program, { ...source, definition }, (id) => carriedId(id, deploymentId)) };
  };
  const taken: Carried[] = [own(key)];
  // `taken` grows while it is walked, so the Calls of what is taken are followed too. Each process is taken once.
  for (const { copy } of taken) {
    for (const call of copy.elements.map(callPayload)) {
      const name = call === null ? null : calledName(call, byKey);
      if (name === null) continue;
      for (const process of processesOf(program)) {
        const definition = definitionOf(process);
        const from = (definition["deployment"] ?? deploymentId) as number;
        if (!names(name, definition, byKey) || taken.some((each) => each.key === name.key && each.deploymentId === from)) continue;
        taken.push(from === deploymentId ? own(name.key)
          : { key: name.key, deploymentId: from, copy: copyOf(program, sourceOf(process, definition), (id) => id) });
      }
    }
  }
  return taken;
}

/**
 * The program of the deployment that takes number `as.deploymentId` and gives its processes `as.versions`, or the Call that keeps
 * it from one. `called` holds the newest registered deployment of each key its open Calls name (`openCalls`), as far as there
 * is one; a deployment that declares several of them stands there once. A program without an open Call is answered as it is,
 * unstamped. The stamps are those `Kernel.Population.deploy` gives, so the program is right only for a deployment that takes
 * that very number.
 */
export function programWithCalled(own: KernelJson, as: Readonly<Pick<RegisteredProgram, "deploymentId" | "versions">>,
  called: readonly RegisteredProgram[]): BoundProgram {
  const program = fields(own, "program");
  const options = optionsText(program);
  const byKey = resolvesByKey(program);
  const carried = new Map<string, Carried>();
  const open = openCalls(own);
  if (open.length === 0) return { program: own };
  const messages = new MessageIds(program);
  messages.taken(jsonList(program["elements"], "elements"), rootDefinition(program)["namespace"]);
  for (const call of open) {
    const foundIn = ({ deploymentId, versions }: RegisteredProgram): FoundDeployment => ({ deploymentId, version: versionIn(versions, call.key) });
    const unbound = (cause: Exclude<UnboundCause, UnboundCause.Message>, found: RegisteredProgram | null): BoundProgram =>
      ({ unbound: cause, call, found: found === null ? null : foundIn(found) });
    if (call.binding !== CallBindingKind.Latest) return unbound(UnboundCause.Binding, null);
    const source = called.filter(({ versions }) => versions.some(([key]) => key === call.key))
      .reduce<RegisteredProgram | null>((newest, each) => newest === null || each.deploymentId > newest.deploymentId ? each : newest, null);
    if (source === null) return unbound(UnboundCause.Missing, null);
    const target = fields(source.program, "program");
    if (!byKey && fields(target["identity"], "identity")["namespace"] !== call.namespace) return unbound(UnboundCause.Namespace, source);
    if (optionsText(target) !== options) return unbound(UnboundCause.Options, source);
    for (const each of reached(source, call.key)) {
      const id = JSON.stringify([each.key, each.deploymentId]);
      if (carried.has(id)) continue;
      carried.set(id, each);
      const messageId = messages.taken(each.copy.elements, definitionOf(fields(each.copy.process, "called process"))["namespace"]);
      if (messageId !== null) return { unbound: UnboundCause.Message, call, found: foundIn(source), messageId };
    }
  }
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
