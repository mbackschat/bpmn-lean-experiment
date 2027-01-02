import {
  decodeCanonicalDefinitionVersionStartCommand,
  decodePublicProcessInstanceIdentity,
  InstanceDeletedError,
  UndecodableValueError,
} from "@bpmn-lean/platform-contracts";
import type {
  InstanceDeletion,
  PublicProcessInstanceIdentity,
} from "@bpmn-lean/platform-contracts";

import {
  ConfirmedProcessInstanceIntegrityError,
  ConfirmedProcessInstanceState,
} from "./confirmed-process-instance-contracts.js";
import type {
  ConfirmedProcessInstanceOperatePublication,
  ConfirmedProcessInstancePublication,
  ConfirmedProcessInstanceRecord,
  ConfirmedProcessInstanceStart,
  DirectProcessInstanceIntent,
  FoundStart,
  InstanceStarter,
} from "./confirmed-process-instance-contracts.js";

const sha256Pattern = /^[0-9a-f]{64}$/u;

export function snapshotConfirmedPublication(
  publication: ConfirmedProcessInstancePublication,
): ConfirmedProcessInstancePublication {
  const instance = decodePublicProcessInstanceIdentity(publication.instance);
  return {
    instance,
    locator: requireNonemptyWellFormed(publication.locator, "locator"),
  };
}

export function encodePublicInstance(
  instance: PublicProcessInstanceIdentity,
): string {
  return JSON.stringify(decodePublicProcessInstanceIdentity(instance));
}

export function decodePublicInstance(encoded: string): PublicProcessInstanceIdentity {
  return decodePublicProcessInstanceIdentity(JSON.parse(encoded));
}

export function snapshotDirectIntent(
  intent: DirectProcessInstanceIntent,
): DirectProcessInstanceIntent {
  const protocol = requireNonemptyWellFormed(intent.protocol, "intent.protocol");
  if (!sha256Pattern.test(intent.intentSha256)) {
    throw new UndecodableValueError("intent.intentSha256 must be a lowercase SHA-256 digest");
  }
  return { protocol, intentSha256: intent.intentSha256 };
}

export function encodeDirectIntent(
  intent: DirectProcessInstanceIntent | null,
): string | null {
  return intent === null ? null : JSON.stringify(snapshotDirectIntent(intent));
}

export function decodeDirectIntent(
  encoded: string | null,
): DirectProcessInstanceIntent | null {
  if (encoded === null) {
    return null;
  }
  const value: unknown = JSON.parse(encoded);
  if (typeof value !== "object" || value === null || Array.isArray(value)) {
    throw new UndecodableValueError("stored direct intent must be an object");
  }
  const candidate = value as Record<string, unknown>;
  const keys = Object.keys(candidate).sort();
  if (
    keys.length !== 2 ||
    keys[0] !== "intentSha256" ||
    keys[1] !== "protocol" ||
    typeof candidate.protocol !== "string" ||
    typeof candidate.intentSha256 !== "string"
  ) {
    throw new UndecodableValueError("stored direct intent has an invalid shape");
  }
  return snapshotDirectIntent({
    protocol: candidate.protocol,
    intentSha256: candidate.intentSha256,
  });
}

export function snapshotStartCommandBytes(bytes: Uint8Array): Uint8Array {
  if (!(bytes instanceof Uint8Array)) {
    throw new UndecodableValueError("startCommandBytes must be canonical UTF-8 bytes");
  }
  const snapshot = Uint8Array.from(bytes);
  decodeCanonicalDefinitionVersionStartCommand(snapshot);
  return snapshot;
}

export function decodeStartCommandBytes(
  bytes: Uint8Array | null,
): Uint8Array | null {
  return bytes === null ? null : snapshotStartCommandBytes(bytes);
}

/**
 * A row without a command is `confirmed`: another start than a direct one, or a direct one found in the engine, whose intent alone is known.
 * The note of a deleted instance has lost both.
 */
export function requireDirectEvidence(
  intent: DirectProcessInstanceIntent | null,
  startCommandBytes: Uint8Array | null,
  state: ConfirmedProcessInstanceState,
): void {
  if (intent === null && startCommandBytes !== null) throw new UndecodableValueError("a stored start command needs its intent");
  if (startCommandBytes === null && !wasConfirmed(state)) {
    throw new UndecodableValueError("only a confirmed row may omit the start command");
  }
}

/** Whether the engine confirmed the start at some time, also where the instance is deleted by now. */
export function wasConfirmed(state: ConfirmedProcessInstanceState): boolean {
  return state === ConfirmedProcessInstanceState.Confirmed || state === ConfirmedProcessInstanceState.Deleted;
}

/** The member a row has for its deletion, which the note of a deleted instance has and no other row. */
export function deletionMember(state: ConfirmedProcessInstanceState, deletion: InstanceDeletion | undefined): Readonly<{ deletion?: InstanceDeletion }> {
  if ((state === ConfirmedProcessInstanceState.Deleted) !== (deletion !== undefined)) {
    throw new UndecodableValueError("a stored instance tells when it was deleted exactly where it is deleted");
  }
  return deletion === undefined ? {} : { deletion: { ...deletion } };
}

/** The row, unless it is the note of a deleted instance, whose identity begins nothing more: that is thrown. */
export function requireNotDeleted<Row extends ConfirmedProcessInstanceRecord | null>(record: Row): Row {
  if (record?.deletion !== undefined) throw new InstanceDeletedError(record.instance.processInstanceId, record.deletion);
  return record;
}

/** What Operate gets of a confirmed instance. */
export function operatePublication({ instance, locator, startCommandBytes }: ConfirmedProcessInstanceStart): ConfirmedProcessInstanceOperatePublication {
  const { businessKey } = startCommandBytes === null ? {} : decodeCanonicalDefinitionVersionStartCommand(startCommandBytes);
  return { instance: structuredClone(instance), locator, ...(businessKey === undefined ? {} : { businessKey }) };
}

/** The member a start has for its starter, none where it is not known. */
export function starterMember(starter: InstanceStarter | undefined): Readonly<{ starter?: InstanceStarter }> {
  if (starter === undefined) return {};
  return { starter: { person: starter.person === null ? null : requireNonemptyWellFormed(starter.person, "starter.person") } };
}

/** Whether nobody can tell who began a start: the engine held it already, and its name of a starter does not stand in it. */
export function isStarterLost({ found, provesStarter }: FoundStart): boolean {
  return found === true && provesStarter !== true;
}

/** The two columns of a starter, both empty where it is not known. */
export function storedStarter(starter: InstanceStarter | undefined): readonly [kind: "person" | "nobody" | null, name: string | null] {
  const known = starterMember(starter).starter;
  if (known === undefined) return [null, null];
  return known.person === null ? ["nobody", null] : ["person", known.person];
}

export function decodeStarter(kind: unknown, name: string | null): InstanceStarter | undefined {
  if (kind === null && name === null) return undefined;
  if (kind === "nobody" && name === null) return { person: null };
  if (kind === "person" && name !== null) return { person: requireNonemptyWellFormed(name, "stored starter") };
  throw new UndecodableValueError("a stored starter is a person with a name, nobody, or not known");
}

/** Whether both are persons and not the same one. Of a starter that is not known nothing can be told. */
export function isOtherPerson(held: InstanceStarter | undefined, asking: InstanceStarter | undefined): boolean {
  const [holder, asker] = [held?.person ?? null, asking?.person ?? null];
  return holder !== null && asker !== null && holder !== asker;
}

export function samePublication(
  left: ConfirmedProcessInstancePublication,
  right: ConfirmedProcessInstancePublication,
): boolean {
  return left.locator === right.locator &&
    encodePublicInstance(left.instance) === encodePublicInstance(right.instance);
}

export function sameIntent(
  left: DirectProcessInstanceIntent | null,
  right: DirectProcessInstanceIntent | null,
): boolean {
  return encodeDirectIntent(left) === encodeDirectIntent(right);
}

export function sameStartCommandBytes(
  left: Uint8Array | null,
  right: Uint8Array | null,
): boolean {
  if (left === null || right === null) return left === right;
  return left.byteLength === right.byteLength &&
    left.every((value, index) => value === right[index]);
}

/** Whether both rows hold the same start, however far each of them came. */
export function sameStart(left: ConfirmedProcessInstanceRecord, right: ConfirmedProcessInstanceRecord): boolean {
  return samePublication(left, right) &&
    sameIntent(left.intent, right.intent) &&
    sameStartCommandBytes(left.startCommandBytes, right.startCommandBytes) &&
    left.starter?.person === right.starter?.person;
}

/** Whether the row that stands at the address of `asked` is that very start. The note of a deleted instance has lost what it began with. */
export function holdsStart(held: ConfirmedProcessInstanceRecord, asked: ConfirmedProcessInstanceStart): boolean {
  return samePublication(held, asked) && (held.state === ConfirmedProcessInstanceState.Deleted ||
    (sameIntent(held.intent, asked.intent) && sameStartCommandBytes(held.startCommandBytes, asked.startCommandBytes)));
}

export function sameConfirmedRecord(
  left: ConfirmedProcessInstanceRecord,
  right: ConfirmedProcessInstanceRecord,
): boolean {
  return left.state === right.state &&
    left.operatePending === right.operatePending &&
    left.workPending === right.workPending &&
    sameStart(left, right);
}

export function requireState(value: string): ConfirmedProcessInstanceState {
  if (Object.values(ConfirmedProcessInstanceState).includes(
    value as ConfirmedProcessInstanceState,
  )) {
    return value as ConfirmedProcessInstanceState;
  }
  throw new UndecodableValueError("stored confirmed Process-instance state is invalid");
}

/** The row a store returned for `processInstanceId`; one stored under another identity may not be followed, moved or answered from. */
export function requireOwnInstance(
  processInstanceId: string,
  record: ConfirmedProcessInstanceRecord,
): ConfirmedProcessInstanceRecord {
  if (record.instance.processInstanceId !== processInstanceId) {
    throw new ConfirmedProcessInstanceIntegrityError(processInstanceId, "the store answered with another instance's row");
  }
  return record;
}

export function requireAllowedTransition(
  expected: ConfirmedProcessInstanceState,
  next: ConfirmedProcessInstanceState,
): void {
  const allowed = nextState(expected);
  if (!allowed.includes(next)) {
    throw new ConfirmedProcessInstanceIntegrityError("state-transition");
  }
}

/** Whether the row is a direct start that was found in the engine, of which the platform knows the intent and not the command. */
export function lacksStartCommand(record: ConfirmedProcessInstanceRecord): boolean {
  return record.state === ConfirmedProcessInstanceState.Confirmed && record.intent !== null && record.startCommandBytes === null;
}

/** The row `held` makes in the place of `judged`, which a `confirmed` or `deleted` one never leaves, unless `held` is the same start and has the command it lacks. */
export function takenOver(judged: ConfirmedProcessInstanceRecord, held: ConfirmedProcessInstanceStart): ConfirmedProcessInstanceRecord {
  const completes = lacksStartCommand(judged) && samePublication(judged, held) && sameIntent(judged.intent, held.intent);
  if ((wasConfirmed(judged.state) && !completes) || judged.instance.processInstanceId !== held.instance.processInstanceId) {
    throw new ConfirmedProcessInstanceIntegrityError(judged.instance.processInstanceId, "only another start of the same address takes the place of an unconfirmed one");
  }
  return snapshotRecord({
    ...snapshotConfirmedPublication(held), intent: held.intent, startCommandBytes: held.startCommandBytes, ...starterMember(held.starter),
    state: ConfirmedProcessInstanceState.Confirmed, operatePending: true, workPending: true,
  });
}

export function snapshotRecord(
  record: ConfirmedProcessInstanceRecord,
): ConfirmedProcessInstanceRecord {
  const intent = record.intent === null ? null : snapshotDirectIntent(record.intent);
  const startCommandBytes = decodeStartCommandBytes(record.startCommandBytes);
  requireDirectEvidence(intent, startCommandBytes, record.state);
  deletionMember(record.state, record.deletion);
  return {
    ...structuredClone(record),
    intent,
    startCommandBytes,
  };
}

function nextState(
  state: ConfirmedProcessInstanceState,
): readonly ConfirmedProcessInstanceState[] {
  switch (state) {
    case ConfirmedProcessInstanceState.Reserved:
      return [
        ConfirmedProcessInstanceState.Starting,
        ConfirmedProcessInstanceState.IntegrityFailure,
      ];
    case ConfirmedProcessInstanceState.Starting:
      return [
        ConfirmedProcessInstanceState.Confirmed,
        ConfirmedProcessInstanceState.Indeterminate,
        ConfirmedProcessInstanceState.IntegrityFailure,
        ConfirmedProcessInstanceState.AddressTaken,
      ];
    case ConfirmedProcessInstanceState.Indeterminate:
      return [
        ConfirmedProcessInstanceState.Confirmed,
        ConfirmedProcessInstanceState.IntegrityFailure,
        ConfirmedProcessInstanceState.AddressTaken,
      ];
    case ConfirmedProcessInstanceState.IntegrityFailure:
      return [ConfirmedProcessInstanceState.AddressTaken];
    // Only the decision over ended instances deletes one, in the transaction that marks its other records.
    case ConfirmedProcessInstanceState.Confirmed:
    case ConfirmedProcessInstanceState.AddressTaken:
    case ConfirmedProcessInstanceState.Deleted:
      return [];
    default:
      return assertNever(state);
  }
}

function requireNonemptyWellFormed(value: string, label: string): string {
  if (
    typeof value !== "string" ||
    value.length === 0 ||
    !value.isWellFormed()
  ) {
    throw new UndecodableValueError(`${label} must be nonempty well-formed Unicode`);
  }
  return value;
}

function assertNever(value: never): never {
  throw new TypeError(`Unsupported confirmed publication state: ${String(value)}`);
}
