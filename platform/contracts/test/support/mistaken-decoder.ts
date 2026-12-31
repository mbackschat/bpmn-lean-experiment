/** What a decoder throws that has a mistake: neither its class nor anything else of it says that a stored value is damaged. */
export const mistake = new RangeError("a mistake in a decoder, which quotes the customer");

/** Runs `run` while every check of a stored identity of `processInstanceId` but the first `sound` ones fails by a mistake in the program, in whichever store it is. */
export async function withMistakeAt<Result>(processInstanceId: string, run: () => Promise<Result>, sound = 0): Promise<Result> {
  const stringify = JSON.stringify;
  let checks = 0;
  JSON.stringify = ((value: unknown, ...rest: []) => {
    if (typeof value === "object" && value !== null && Object.hasOwn(value, "definition") && Reflect.get(value, "processInstanceId") === processInstanceId && (checks += 1) > sound) throw mistake;
    return stringify(value, ...rest);
  }) as typeof JSON.stringify;
  try {
    return await run();
  } finally {
    JSON.stringify = stringify;
  }
}
