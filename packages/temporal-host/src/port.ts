/**
 * The slice of the kernel's host interface this host reads ([architecture](../../../docs/kernel/ARCHITECTURE-SPEC.md#host-interface)).
 *
 * Views arrive in the JSON the kernel's runner renders for them (`Kernel.Run.hostViewJson`, `requirementsJson`), so
 * every value here is plain JSON: it crosses Temporal payloads and queries as is, and the Lean runner's `--host-view`
 * output is a valid fixture. Program, state and input stay opaque type parameters; only `kernel-port.ts` and
 * `population-port.ts` bind them to the TypeScript kernel, so this module never imports the kernel. A host module that
 * imports it reaches only its published interface (guard 4's host clause, `scripts/kernel-guards-host.ts`).
 */

export type JsonValue =
  | null
  | boolean
  | number
  | string
  | readonly JsonValue[]
  | { readonly [key: string]: JsonValue };

/**
 * A public occurrence identity (`Kernel.Run.referenceJson`): `role` names the counter that numbered it, absent for the
 * element's own, so a Multi-Instance body stays apart from its first instance; its roles are the published reference's
 * (`scenario.schema.json#/$defs/publishedOccurrenceId`), which scripts/occurrence-role-schema.test.ts holds them to.
 */
export interface OccurrenceId {
  readonly processInstanceId: string;
  readonly elementId: string;
  readonly activation: number;
  readonly role?: "multiInstanceBody" | "job" | "errorExit";
}

/** A journal key (`Kernel.Run.keyJson`): a Multi-Instance body and its instances number apart under `role`, always written. */
export interface OccurrenceKey extends Omit<OccurrenceId, "role"> {
  readonly role: string;
}

/** A variable binding in the scenario contract's `variableValue` form. */
export interface Binding {
  readonly name: string;
  readonly value: JsonValue;
}

/**
 * `failures` counts the incidents this effect occurrence has had; a retry reopens it with the same activation and one
 * run left. `retries` is the runs of its job left once one failed, `null` before the first failure: each failed run is
 * an input of its own, after which the effect waits for its next run, so the pair names one run. `dueMs` is the
 * logical time that run is due at once a retry cycle moved it (`camunda:failedJobRetryTimeCycle`), `null` when it is
 * due at once: CIB's job executor acquires no job before its due date.
 */
export interface EffectView {
  readonly protocol: string;
  readonly operation: string;
  readonly arguments: readonly Binding[];
  readonly failures: number;
  readonly retries: number | null;
  readonly dueMs: number | null;
}

export interface IncidentView {
  readonly generation: number;
  readonly cancellable: boolean;
}

/**
 * How a wait ends (`Kernel.Run.closingJson`): by a variable write, by a caller's input, or by work of the host's own. The
 * one source of what the host arms, starts and awaits (`host-machine.ts`, `hostWork`), so a wait whose incident is open,
 * which a caller's command ends, asks the host for nothing.
 *
 * A `timerFire` ends a Timer at its deadline or the job of an asynchronous continuation at its due time, `dueMs`; its
 * `failures` and `retries` name its attempt as an effect's do.
 */
export type WaitEnds =
  | { readonly by: "write" }
  | { readonly by: "caller"; readonly input: "command" | "deliver" }
  | { readonly by: "host"; readonly input: "timerFire"; readonly dueMs: number; readonly failures: number; readonly retries: number | null }
  | { readonly by: "host"; readonly input: "effectResult"; readonly effect: EffectView };

/** One open wait as `Kernel.Run.waitJson` renders it: a detail is present exactly when the wait has it. */
export interface WaitView {
  readonly id: OccurrenceId;
  readonly definition?: JsonValue;
  readonly ends: WaitEnds;
  readonly period?: number;
  readonly channel?: JsonValue;
  readonly criteria?: readonly string[];
  readonly incident?: IncidentView;
  readonly userTask?: JsonValue;
}

/** What caused a micro-step (`Kernel.Run.causeJson`); publication shows it as the transition's role. */
export interface CauseView {
  readonly kind: string;
  readonly [field: string]: JsonValue;
}

/** `parent` is the occurrence owning the nearest enclosing scope when this one began, null at its instance's root. */
export interface StartedView {
  readonly occurrence: OccurrenceKey;
  readonly parent: OccurrenceKey | null;
  readonly sourceType: string;
}

/**
 * A process instance began (`Kernel.Run.transitionJson`): `definition` is null for the program's own process, which the
 * root instance runs, and `caller` null for the root instance.
 */
export interface InstanceView {
  readonly processInstanceId: string;
  readonly definition: JsonValue;
  readonly businessKey: string | null;
  readonly caller: OccurrenceKey | null;
}

/** One firing an interruption overtook (`Kernel.DroppedFact`): consumed, its work cancelled before it began. */
export interface DroppedView {
  readonly occurrence: OccurrenceKey;
  readonly interruptedBy: OccurrenceKey;
}

export interface EndedView {
  readonly occurrence: OccurrenceKey;
  readonly terminal: string;
}

/**
 * One micro-step's occurrence facts (`Kernel.Run.transitionJson`); `ready`, absent when empty, names the occurrences the
 * micro-step leaves in BPMN's Ready state (held, PD2), `activated`, absent when empty, those it moves from Ready to
 * Active (released, BPMN 2.0.2 §10.4.2), `instances`, absent when empty, the process instances it began, and `dropped`,
 * absent when empty, the firings it consumed without their work.
 */
export interface TransitionView {
  readonly cause: CauseView;
  readonly element: string | null;
  readonly started: readonly StartedView[];
  readonly ended: readonly EndedView[];
  readonly ready?: readonly OccurrenceKey[];
  readonly activated?: readonly OccurrenceKey[];
  readonly instances?: readonly InstanceView[];
  readonly dropped?: readonly DroppedView[];
}

/** PROBE: an open wait with all that a look can exclude it by; `vars` is `null` for "ask me" (`intake.ts`). */
export interface WaitEntryView {
  readonly wait: string;
  readonly name: string;
  readonly key: string | null;
  readonly vars: readonly (readonly [name: string, fingerprint: number])[] | null;
}

/** One open wait's address (`Kernel.Run.addressJson`): its Message channel and literal name, or its Signal address. */
export interface WaitAddressView {
  readonly occurrence: OccurrenceId;
  readonly message?: { readonly channel: JsonValue; readonly name?: string };
  readonly signal?: JsonValue;
}

/**
 * `Kernel.Host.View`: the journal holds the facts of the last committed input only; `broadcasts` are the Signals that
 * input threw to the population and `addresses` the open waits' addresses, each absent when empty.
 */
export interface HostView {
  readonly status: string;
  readonly openWaits: readonly WaitView[];
  readonly journal: readonly TransitionView[];
  readonly failure?: JsonValue;
  readonly broadcasts?: readonly JsonValue[];
  readonly addresses?: readonly WaitAddressView[];
}

/** `Kernel.Host.Requirements`; `maxConcurrentWaits` is `null` when the program's shape bounds nothing. */
export interface Requirements {
  readonly timers: boolean;
  readonly messages: boolean;
  readonly effects: boolean;
  readonly userTasks: boolean;
  readonly calls: boolean;
  /** Whether a step can ask the host inside its transaction (`HostRequest`), which this host has no loop for. */
  readonly requests: boolean;
  readonly maxConcurrentWaits: number | null;
}

/** A Script Task's model content: JavaScript runs as a recorded effect (owner decision, PC-AUTO-05/06). */
export interface ScriptSource {
  readonly format: string;
  readonly source: string;
  readonly resultVariable: string | null;
  /** What the program stores of a text the Script completes with (`ProfileOptions.bounds`). */
  readonly resultBounds: { readonly textBytes: number; readonly canonicalBytes: number };
}

/** The update an input travels on, one per kernel input kind; `start` travels as the Workflow start. */
export enum Route {
  Start = "start",
  Command = "command",
  Deliver = "deliver",
  TimerFire = "timerFire",
  EffectResult = "effectResult",
}

export enum EffectResultKind {
  Success = "success",
  BusinessFailure = "businessFailure",
  TechnicalFailure = "technicalFailure",
  Unsupported = "unsupported",
}

/**
 * What an effect handler observed, the Activity's business result. A technical failure is the CIB-visible failure
 * that the profile turns into a retry or an incident; a thrown error is one only when it is the last that the handler has
 * in one run (`handler-errors.ts`), and the kernel sees no other. `unsupported` names a value or
 * behavior the portable domain cannot represent (`EffectOutcome.unsupported`), never a transport or infrastructure failure.
 */
export type EffectResult =
  | { readonly kind: EffectResultKind.Success; readonly outputs: readonly Binding[] }
  | {
      readonly kind: EffectResultKind.BusinessFailure;
      readonly code: string;
      readonly message: string | null;
      readonly outputs: readonly Binding[];
    }
  | { readonly kind: EffectResultKind.TechnicalFailure }
  | { readonly kind: EffectResultKind.Unsupported; readonly code: string };

/**
 * How a Script failed, the message of its technical failure and so its incident's `cause`. CIB keeps an exception's text there; a
 * code of this form is none (CIB-LIM-0171).
 */
export enum ScriptFailure {
  /** It ended the process it ran in, for no reason the host knows. */
  Ended = "script-process-ended",
  /** It lost its process as often as `lostProcessBudget` allows, by no doing of its own that the host knows. */
  Lost = "script-process-lost",
  Memory = "script-memory-exceeded",
  /** A variable it would see has a name JavaScript keeps for itself. */
  Name = "script-name-unbindable",
  Threw = "script-error-thrown",
  Time = "script-time-exceeded",
}

/** What a Script's evaluation gave. How it failed is the host's own code; a handler's answer has none and is not read with one. */
export type ScriptResult = EffectResult | { readonly kind: EffectResultKind.TechnicalFailure; readonly scriptFailure: ScriptFailure };

/** One decoded stimulus: its command identifier and the kernel input. */
export interface DecodedStimulus<I> {
  readonly commandId: string;
  readonly input: I;
}

/**
 * The kernel's verdict on one input, or the host's where `capacity` says so. A rejected input never changes state; `outcome`
 * is the canonical name.
 */
export type StepResult<S> =
  | { readonly committed: true; readonly state: S }
  | StepRefusal;
export interface StepRefusal {
  readonly committed: false;
  readonly rejected: boolean;
  readonly outcome: string;
  readonly code: string;
  readonly capacity: boolean;
}

/** Everything the host asks of the kernel but for admission, which a Workflow never runs (`run-verdict.ts`). `decode*` throw `TypeError` on malformed input, a harness error. */
export interface KernelPort<P, S, I> {
  readonly decodeProgram: (json: JsonValue) => P;
  readonly requirements: (program: P) => Requirements;
  readonly capabilities: (program: P) => JsonValue;
  readonly decodeStimulus: (json: JsonValue) => DecodedStimulus<I>;
  readonly route: (input: I) => Route;
  /** The firing of the timer due at `deadlineMs`, applied at logical time `atMs`. */
  readonly timerInput: (timer: OccurrenceId, deadlineMs: number, atMs: number) => I;
  /** The effect result of an answer as JSON carries it, a Script's if `ofScript`, its outputs in the kernel's order, or why the kernel cannot read it. */
  readonly readEffectResult: (answer: unknown, ofScript: boolean) => { readonly result: ScriptResult } | { readonly refusal: string };
  /** The arrival of `result`, which `readEffectResult` read; any other may throw. */
  readonly effectInput: (effect: OccurrenceId, result: ScriptResult, atMs: number) => I;
  readonly step: (program: P, before: S | null, input: I) => StepResult<S>;
  readonly hostView: (program: P, state: S) => HostView;
  /** The logical time `state` was committed at, before which the kernel takes no input. */
  readonly logicalTimeMs: (state: S) => number;
  /** The canonical state observation (`Kernel.Run.observationJson`). */
  readonly observation: (program: P, state: S) => JsonValue;
  /** What the open User Task `task` shows under each of `names` that has a value (`Kernel.Run.taskValuesJson`), `null` where no such task is open. */
  readonly taskValues: (program: P, state: S, task: OccurrenceId, names: readonly string[]) => JsonValue;
  readonly encodeState: (state: S) => JsonValue;
  /** A state `encodeState` wrote for `program`, which the decode checks against that program's identity bound. */
  readonly decodeState: (program: P, json: JsonValue) => S;
  /** The Script Task an effect wait runs, `null` for any other effect. */
  readonly scriptOf: (program: P, wait: WaitView) => ScriptSource | null;
}

/**
 * A kernel value in the continuation codec's form (`wire-codec.ts`): the population driver carries it and hands it back
 * to the binding, never reads it.
 */
export type Wire = JsonValue;

/** A population receiver as the host routes it: a waiting occurrence, or a root start Event of a deployment. */
export type ReceiverView =
  | { readonly kind: "occurrence"; readonly occurrence: OccurrenceId }
  | { readonly kind: "start"; readonly deploymentId: number; readonly startEvent: string };

/** A population command's definition selector: the current deployment of a key, or one deployment. */
/**
 * A process key's record of the compact registry (`Kernel.Population.CompactRegistry`): the number of registered
 * deployments containing it and, for a root key, its current deployment's entry.
 */
export interface KeyRecord {
  readonly key: string;
  readonly count: number;
  readonly current: { readonly deploymentId: number; readonly messageStartNames: readonly string[] } | null;
}

export type SelectorView = { readonly processKey: string } | { readonly deploymentId: number };

/**
 * What the driver reads of a population command to route it; `command` is the decoded command, which every other
 * question about it is asked of. A publication's `executions` and `starts` say whether its mode reaches waiting
 * instances and root starts.
 */
export type CommandView =
  | {
      readonly kind: "publish";
      readonly commandId: string;
      readonly definition: SelectorView | null;
      readonly executions: boolean;
      readonly starts: boolean;
      readonly channel: JsonValue | null;
      readonly name: string | null;
    }
  | { readonly kind: "broadcast"; readonly commandId: string; readonly address: JsonValue; readonly hasVariables: boolean }
  | { readonly kind: "evaluateConditions"; readonly commandId: string; readonly definition: SelectorView | null }
  | { readonly kind: "timerStart"; readonly commandId: string; readonly deploymentId: number; readonly startEvent: string; readonly dueMs: number }
  /** A job definition's overriding priority, which the kernel answers `unsupported` with `code` while priorities are refused. */
  | { readonly kind: "overrideJobPriority"; readonly commandId: string; readonly code: string };

/** What `fanOutNext` names: a receiver to reach, an intent's snapshot to take, or the finished entries. */
export type FanOutStep =
  /** `emission` is null for a start the command names itself (a Conditional evaluation's). */
  | { readonly kind: "reach"; readonly receiver: Wire; readonly view: ReceiverView; readonly emission: Wire | null }
  | { readonly kind: "snapshot"; readonly address: JsonValue; readonly emission: Wire; readonly emitter: string | null }
  | { readonly kind: "done"; readonly entries: readonly Wire[]; readonly stopped: boolean };

/** What became of a due date of a Timer start that the population was asked to start. */
export enum TimerVerdictKind {
  Started = "started",
  /** The clock that judged it had not reached the date. */
  TooEarly = "tooEarly",
  /** It started an instance before, or an earlier one was passed over so long ago that nobody can tell. */
  Used = "used",
  /** Another version of the process is current. */
  Superseded = "superseded",
  /** The population holds no such deployment, or nobody can read it any more. */
  Undeployed = "undeployed",
  /** The population is no more (`population-gone.ts`); whether it took the question before is not known. */
  Gone = "gone",
  Refused = "refused",
  /** Its answer will not come: whether it started an instance is not known. */
  AnswerLost = "answerLost",
}

export type TimerVerdict =
  | { readonly kind: TimerVerdictKind.Started; readonly processInstanceId: string }
  | { readonly kind: TimerVerdictKind.TooEarly | TimerVerdictKind.Used | TimerVerdictKind.Superseded | TimerVerdictKind.AnswerLost }
  | { readonly kind: TimerVerdictKind.Undeployed | TimerVerdictKind.Gone | TimerVerdictKind.Refused; readonly code: string };

/** A resolution the driver reached, in parts the binding renders (`Kernel.Run.resolutionJson`). */
export type ResolutionParts =
  | { readonly kind: "committed"; readonly target: Wire; readonly cascade: readonly Wire[] }
  | { readonly kind: "failed"; readonly target: Wire; readonly failure: Wire }
  | { readonly kind: "fanOut"; readonly entries: readonly Wire[] }
  | { readonly kind: "noMatch" }
  | { readonly kind: "ambiguous" }
  | { readonly kind: "rejected"; readonly code: string }
  | { readonly kind: "unsupported"; readonly code: string };

/** A command-level refusal of a publication, which carries the code it is ordered by. */
export type RefusalParts = Extract<ResolutionParts, { readonly kind: "rejected" | "unsupported" }>;

/**
 * One chain's receiver scan for a publication: the open waits it reaches, each `[target, channel]`, or the publication's
 * refusal when a reached wait refuses its criteria (a modeled key outside the key domain), which is the command's.
 */
export type MessageScan =
  | { readonly kind: "receivers"; readonly receivers: readonly (readonly [Wire, Wire])[] }
  | { readonly kind: "refused"; readonly refusal: RefusalParts };

/** A population input's step: its committed state, or the kernel's failure. */
export type PopulationStep<S> = { readonly kind: "committed"; readonly state: S } | { readonly kind: "failed"; readonly failure: Wire };

/** A start's step, or `passed` when it is a Conditional start whose predicate does not hold over its start input. */
export type PopulationStartStep<S> = PopulationStep<S> | { readonly kind: "passed" };

/** What reaching one receiver did: no longer a receiver, a committed step and the intents it left, or a refusal. */
export type ReachOutcome =
  | { readonly kind: "skipped" }
  | { readonly kind: "passed" }
  | { readonly kind: "committed"; readonly instanceId: string; readonly intents: readonly Wire[] }
  /** `deploymentId` is that of the instance a delivery failed in, which only the instance knows; whoever asks for a start names its own. */
  | { readonly kind: "failed"; readonly failure: Wire; readonly deploymentId?: number };

/** The canonical bytes of the largest delivery and of the largest start that the population derives of one intent, whoever receives it. */
export interface DerivedBytes {
  readonly delivery: number;
  readonly start: number;
}

/**
 * Everything the population ingress and the Workflows that answer it ask of the kernel's population layer
 * (`Kernel.Population.*`, [population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress)). Kernel
 * values cross it as `Wire`, except a fan-out machine `M`, the binding's own value: one fan-out records an entry per
 * receiver, so re-encoding it at every action would make a fan-out quadratic in its receivers; it crosses as `Wire` only
 * through `machineWire` and `machineOf`. Every match, order, budget, identity and verdict is the kernel's. Decoders
 * throw `TypeError` on malformed input, a caller fault.
 */
export interface PopulationPort<P, S, M> {
  readonly decodeCommand: (kind: string, json: JsonValue) => { readonly view: CommandView; readonly command: Wire };
  // The ingress, over deployment summaries.
  readonly deploymentSummary: (program: P) => Wire;
  /**
   * The canonical bytes of the program's longest published identifier (`publishedWithinBound`), which bounds any
   * element or start event it names.
   */
  readonly identifierBytes: (program: P) => number;
  /**
   * Whether every identifier and name the host publishes of the program is within its bound, else a deployment or start
   * is refused `host.capacity.elementIdentifier`: an element's or boundary's, a sequence flow's, or a referenced
   * Message's, Interface's, Operation's or Signal's identifier within `chainCapacity.elementIdentifierBytes` UTF-8 bytes,
   * and a literal Message or Signal name or a published Signal namespace within the kernel's `nameWithinBound`
   * characters (CIB-LIM-0142).
   */
  readonly publishedWithinBound: (program: P) => boolean;
  /** The UTF-8 bytes an instance identity of the program may take at most (`Bounds.instanceIdentityBytes`, OD14). */
  readonly identityBytes: (program: P) => number;
  /**
   * The compact registry of no deployment (`Kernel.Population.CompactRegistry`). The ingress keeps only a registry's
   * readings, at most one per Message correlation reading; its key records live in the key shards (`population-keys.ts`).
   */
  readonly emptyRegistry: Wire;
  /**
   * The process keys and Message start names whose records a registration of the summary `candidate` reads: its root key
   * and every key it contains, and its root Message start names
   * (`Kernel.Laws.Population.Deploy.registerSummary_agrees`).
   */
  readonly registryReads: (candidate: Wire) => { readonly keys: readonly string[]; readonly names: readonly string[] };
  /** The version a registered summary gives each process of its own document. */
  readonly summaryVersions: (summary: Wire) => readonly (readonly [string, number])[];
  /** The root process key of a registered summary, whose record a Timer start check reads. */
  readonly summaryKey: (summary: Wire) => string;
  /**
   * The part of the compact registry the key records `records` hold, with the readings of `readings`: over records read
   * for a registration's or a Timer start's keys and names, the kernel answers as over the whole registry
   * (`Kernel.Laws.Population.Deploy.registerSummary_agrees`, `Kernel.Laws.Population.timerStartCheck_agrees`).
   */
  readonly projectedRegistry: (readings: Wire, records: readonly KeyRecord[]) => Wire;
  /** The key records of a compact registry part, each key's count and current entry. */
  readonly registryRecords: (registry: Wire) => readonly KeyRecord[];
  /** `registry` holding only its readings. */
  readonly readingsOf: (registry: Wire) => Wire;
  /**
   * The registered summary and its versions, or the kernel's refusal (`deployment.messageStartName`), over the part of
   * the compact registry of the deployments registered before it that the registration reads (`registryReads`);
   * `registry` is that part with the summary registered.
   */
  readonly registerSummary: (registry: Wire, deploymentId: number, candidate: Wire, atMs: number) =>
    { readonly summary: Wire; readonly key: string; readonly versions: readonly (readonly [string, number])[]; readonly registry: Wire } |
    { readonly refused: string };
  /** The ordinal of the deployment current for `key`, `null` when none registered it. */
  readonly currentOf: (registry: Wire, key: string) => number | null;
  /**
   * A publication's refusal when `publicationFormRefusal` refuses its form, or else `criteriaRefusal` its criteria under
   * the reading of any registered deployment, decided once for the command before any receiver or start is sought
   * (`Kernel.Population.Messages.publish`), else `null`: the receiver scan reads refused criteria as no match.
   */
  readonly publicationRefusal: (registry: Wire, command: Wire) => ResolutionParts | null;
  /**
   * A broadcast's refusal when `broadcastFormRefusal` refuses its form, decided before its receivers are scanned
   * (`Kernel.Population.Signals.broadcast`), else `null`.
   */
  readonly broadcastRefusal: (command: Wire) => ResolutionParts | null;
  /**
   * A Conditional evaluation's refusal when `evaluationFormRefusal` refuses its form, decided before its scope is read
   * (`Kernel.Population.Conditions.evaluateConditions`), else `null`.
   */
  readonly evaluationRefusal: (command: Wire) => ResolutionParts | null;
  /**
   * A publication's refusal when `startCriteriaRefusal` refuses its criteria under the reading of `summary`, the
   * deployment of its sole start candidate, decided where it falls through to that start, else `null`.
   */
  readonly startRefusal: (summary: Wire, command: Wire) => ResolutionParts | null;
  /** The kernel's verdict on a Timer start firing `deployment`'s `startEvent`, the deployment `null` when not registered. */
  readonly timerStartCheck: (registry: Wire, deployment: Wire | null, startEvent: string, dueMs: number, atMs: number,
    consumed: boolean) => string | null;
  readonly startedInstanceId: (commandId: string, deploymentId: number, startEvent: string) => string;
  readonly timerInstanceId: (deploymentId: number, startEvent: string, dueMs: number) => string;
  /** What the rendered resolution of a `timerStart` command says of its date. */
  readonly timerVerdict: (resolution: JsonValue) => TimerVerdict;
  /**
   * The next due instant of the registered deployment `summary`'s root Timer start strictly after `afterMs`, its first
   * when `afterMs` is `null`, or `null` when it has none (`timerOccurrences`).
   */
  readonly nextTimerOccurrence: (summary: Wire, startEvent: string, afterMs: number | null) => number | null;
  /**
   * The position of the root Timer start `startEvent` among the registered deployment `summary`'s Timer starts, the one
   * the kernel's check resolves (`timerStartCheck`), or `null` when it has none; the Timer start ledger names a start by it.
   */
  readonly timerStartIndex: (summary: Wire, startEvent: string) => number | null;
  readonly emissionStartedId: (emission: Wire, commandId: string, deploymentId: number, startEvent: string) => string;
  readonly linearize: (waiting: readonly (readonly [string, readonly Wire[]])[], starts: readonly (readonly [number, readonly Wire[]])[]) => readonly Wire[];
  readonly receiverView: (receiver: Wire) => ReceiverView;
  /** An API broadcast's emission, whose address and variables its scans ask about. */
  readonly broadcastEmission: (command: Wire) => Wire;
  /** An API broadcast's fan-out over its snapshot in its `order`, `null` when the order is no permutation of it. */
  readonly broadcastBegin: (command: Wire, snapshot: readonly Wire[], budget: number) => M | null;
  /** A Conditional evaluation's fan-out over its starts in its `order`, `null` when the order is no permutation of them. */
  readonly conditionsBegin: (command: Wire, starts: readonly Wire[], budget: number) => M | null;
  /** The machine past a Conditional start whose predicate does not hold. */
  readonly fanOutPass: (machine: M) => M;
  /** The fan-out of the intents an instance left, which may reach `budget` receivers. */
  readonly cascadeBegin: (commandId: string, emitter: string, intents: readonly Wire[], budget: number) => M;
  readonly fanOutNext: (machine: M) => FanOutStep;
  readonly fanOutSnapshot: (machine: M, receivers: readonly Wire[]) => M;
  readonly fanOutRecord: (machine: M, entry: Wire, intents: readonly Wire[], emitter: string) => M;
  /** A machine's wire form, flat whatever its length, which `machineOf` inverts. */
  readonly machineWire: (machine: M) => Wire;
  readonly machineOf: (wire: Wire) => M;
  /**
   * What the fan-out has still to do, first item first, each with the canonical bytes `machineWire` writes it in: a
   * receiver it reaches and the emission that reaches it, `null` for one the command names, or a `null` receiver for an
   * intent, whose receivers only its snapshot tells.
   */
  readonly fanOutAhead: (machine: M) => readonly { readonly receiver: Wire | null; readonly emission: Wire | null; readonly bytes: number }[];
  /**
   * The snapshots the fan-out has still to take before a receiver it already holds, in order: those before its next
   * receiver, or where that comes first, those behind it. The same machine's answers hold the same objects.
   */
  readonly fanOutThrown: (machine: M) => readonly Extract<FanOutStep, { readonly kind: "snapshot" }>[];
  /**
   * The instances whose Signals a fan-out that stops here has not brought to everybody, the one it stops at first. A caller's
   * own broadcast is none of theirs: its answer tells the caller.
   */
  readonly fanOutCut: (machine: M) => readonly string[];
  /** The machine with no receiver left to spend, so its next step stops at its next receiver as at its bound. */
  readonly fanOutSpent: (machine: M) => M;
  /** The receivers the fan-out may still reach before it stops at the next. */
  readonly fanOutReach: (machine: M) => number;
  /**
   * The canonical bytes of the largest stop entry (`failed`, `unsupported`, `host.population.fanOutCapacity`) a receiver
   * renders to whose instance identifier and element or start event identifier take at most these canonical bytes.
   */
  readonly stopEntryBytes: (instanceIdBytes: number, identifierBytes: number) => number;
  readonly startReceiver: (deploymentId: number, startEvent: string) => Wire;
  readonly occurrenceReceiver: (target: Wire) => Wire;
  /** An occurrence receiver's target; `TypeError` for a start. */
  readonly receiverTarget: (receiver: Wire) => Wire;
  readonly deliveredEntry: (target: Wire) => Wire;
  readonly skippedEntry: (target: Wire) => Wire;
  readonly failedEntry: (receiver: Wire, failure: Wire) => Wire;
  readonly startedEntry: (summary: Wire, instanceId: string, startEvent: string) => Wire;
  /** `entries` with the stop of a fan-out the host's `budget` cut short coded as the host's `code`. */
  readonly hostCapacityEntries: (entries: readonly Wire[], stopped: boolean, budget: number, code: string) => readonly Wire[];
  readonly renderResolution: (parts: ResolutionParts) => JsonValue;
  readonly renderEntries: (entries: readonly Wire[]) => JsonValue;
  /** The Message delivery of `command`, a publication, to `target` on `channel`. */
  readonly messageDelivery: (command: Wire, target: Wire, channel: Wire) => Wire;
  readonly signalDelivery: (emission: Wire, target: Wire) => Wire;
  /** The start request of a receiver: the trigger, variables and business key its instance starts with. */
  readonly signalStart: (emission: Wire, instanceId: string, startEvent: string) => Wire;
  readonly messageStart: (command: Wire, instanceId: string, startEvent: string, channel: Wire) => Wire;
  readonly timerStartRequest: (instanceId: string, startEvent: string) => Wire;
  readonly conditionStart: (command: Wire, instanceId: string, startEvent: string) => Wire;
  readonly publication: (command: Wire) => Wire;
  readonly messageAddress: (command: Wire) => Wire;
  // A process chain, over its own program and state.
  readonly signalReceivers: (program: P, state: S, address: Wire, emitter: string | null) => readonly Wire[];
  readonly messageReceivers: (program: P, state: S, publication: Wire) => MessageScan;
  /** PROBE: what the parts by name hold of the instance's Message waits `addresses`; `waitOf` names a receiver as its entry does. */
  readonly waitEntries: (state: S, addresses: readonly WaitAddressView[]) => readonly WaitEntryView[];
  readonly waitOf: (target: Wire) => string;
  /** One delivery at `atMs`: `skipped` when it no longer reaches an open item, else the step's commit or failure. */
  readonly populationReach: (program: P, state: S, delivery: Wire, atMs: number) => PopulationStep<S> | { readonly kind: "skipped" };
  /** A start request's start step at `atMs`. */
  readonly populationStart: (program: P, request: Wire, atMs: number) => PopulationStartStep<S>;
  /** A host refusal as a kernel failure: a delivery to a chain that no longer exists, a start refused by the host. */
  readonly hostRefusal: (code: string) => Wire;
  /** A host capacity's refusal (`host.capacity.*`) as a kernel failure: `unsupported`, as the fan-out records its own bound. */
  readonly capacityFailure: (code: string) => Wire;
  /** What the committed `state` hands the population. */
  readonly intentsOf: (program: P, state: S) => readonly Wire[];
  /**
   * The bytes of the largest inputs the population derives of `intent`, one of `intentsOf`: for a receiver whose instance
   * and element identifiers take the most room that the population and the reader admit.
   */
  readonly derivedBytes: (intent: Wire) => DerivedBytes;
  readonly instanceIdOf: (state: S) => string;
  readonly failureCode: (failure: Wire) => string;
  // A deployment, over its program.
  readonly signalStartReceivers: (program: P, deploymentId: number, address: Wire, variables: Wire) => readonly Wire[];
  readonly emissionAddress: (emission: Wire) => Wire;
  readonly emissionVariables: (emission: Wire) => Wire;
  /** The instance whose step threw it, `null` for a broadcast from outside. */
  readonly emissionThrower: (emission: Wire) => string | null;
  /** The root Message starts `message` reaches, each as `[publicStart, channel]`. */
  readonly messageStartCandidates: (program: P, message: Wire) => readonly (readonly [string, Wire])[];
  readonly refusesSignalVariables: (program: P) => boolean;
  /** The public identifiers of the program's root Conditional starts, in document order. */
  readonly conditionalStarts: (program: P) => readonly string[];
}
