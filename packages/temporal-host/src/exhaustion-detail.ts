/**
 * The typed detail Temporal Server gives a RESOURCE_EXHAUSTED status, read from the bytes of `grpc-status-details-bin`: a
 * `google.rpc.Status` whose one `Any` holds a `ResourceExhaustedFailure`. The SDK decodes such details for itself only
 * (`@temporalio/client` 1.27.0 `helpers.js`, `getGrpcStatusDetails`) and exports neither that nor the messages, so the few
 * fields are read here. Whatever is not exactly this form is no such word: a reader that guessed would take a lost answer
 * for a refusal.
 */

const failureType = "type.googleapis.com/temporal.api.errordetails.v1.ResourceExhaustedFailure";
const resourceExhausted = 8;
/** The highest `temporal.api.enums.v1.ResourceExhaustedCause` of SDK 1.27.0; 0 is the unspecified one. */
const lastCause = 13;

type Field = number | Uint8Array;

/**
 * The fields of the protobuf message `bytes` by number, `null` when they are none
 * ([wire format](https://protobuf.dev/programming-guides/encoding/)). It reads the two wire types these messages use.
 */
function fieldsOf(bytes: Uint8Array): ReadonlyMap<number, readonly Field[]> | null {
  const fields = new Map<number, Field[]>();
  let at = 0;
  /** A varint below 2^28, which every number and length here is, `null` for any other. */
  const varint = (): number | null => {
    let value = 0;
    for (let shift = 0; shift < 28; shift += 7) {
      const byte = bytes[at];
      if (byte === undefined) return null;
      at += 1;
      value |= (byte & 127) << shift;
      if (byte < 128) return value;
    }
    return null;
  };
  while (at < bytes.length) {
    const tag = varint();
    const value = tag === null ? null : varint();
    if (tag === null || value === null) return null;
    let field: Field;
    switch (tag & 7) {
      case 0:
        field = value;
        break;
      case 2:
        if (value > bytes.length - at) return null;
        field = bytes.subarray(at, at + value);
        at += value;
        break;
      default: return null;
    }
    fields.set(tag >> 3, [...fields.get(tag >> 3) ?? [], field]);
  }
  return fields;
}

/** The message in the field `number`, which stands once in `message`, `null` otherwise. */
function onlyBytes(message: ReadonlyMap<number, readonly Field[]> | null, number: number): Uint8Array | null {
  const [field, ...more] = message?.get(number) ?? [];
  return field instanceof Uint8Array && more.length === 0 ? field : null;
}

/** Whether `details`, the values of `grpc-status-details-bin`, say that the server had no room, and for which known cause. */
export function saysExhausted(details: readonly (string | Uint8Array)[]): boolean {
  const [bytes, ...more] = details;
  if (!(bytes instanceof Uint8Array) || more.length > 0) return false;
  const status = fieldsOf(bytes);
  if (status?.get(1)?.at(-1) !== resourceExhausted) return false;
  const detail = onlyBytes(status, 3);
  const any = detail === null ? null : fieldsOf(detail);
  const [type, value] = [onlyBytes(any, 1), onlyBytes(any, 2)];
  if (type === null || value === null || new TextDecoder().decode(type) !== failureType) return false;
  const cause = fieldsOf(value)?.get(1)?.at(-1);
  return typeof cause === "number" && cause > 0 && cause <= lastCause;
}
