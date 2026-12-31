/** What a decoder throws for a value that is not what it decodes. A mistake in the decoder itself throws another error, so the two are told apart. */
export class UndecodableValueError extends TypeError {
  constructor(message: string, options?: ErrorOptions) {
    super(message, options);
    this.name = "UndecodableValueError";
  }
}

export function parseStoredJson(json: unknown, label: string): unknown {
  if (typeof json !== "string") throw new UndecodableValueError(`${label} is no JSON text`);
  try {
    return JSON.parse(json);
  } catch (error: unknown) {
    throw new UndecodableValueError(`${label} is no JSON`, { cause: error });
  }
}
