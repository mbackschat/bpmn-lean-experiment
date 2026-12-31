/**
 * How long a reading may stay without a sign of the server. The server gives every answer, also that it has none, within 30 seconds
 * (`defaultAnswerLimitMs` in its `http-adapter.ts`), and the rest is for the way.
 */
const silenceLimitMs = 45_000;

/**
 * The page's one way to the server. A reading that hears nothing for so long is ended, and so fails. A connection that dies without a
 * word, as when a laptop changes networks, else leaves it open for good, and whoever waits for it neither asks again nor tells that
 * what is shown is old. The limit is one of silence, so a long answer on a slow line arrives.
 *
 * Whatever is no reading waits as long as the browser does: ending a claim or an action here would only leave open what became of it.
 */
export const browserFetch: typeof fetch = async (input, init) => {
  if ((init?.method ?? "GET") !== "GET") return await globalThis.fetch(input, init);
  const silence = new AbortController();
  let timer: ReturnType<typeof setTimeout> | undefined;
  const heard = (): void => {
    clearTimeout(timer);
    timer = setTimeout(() => { silence.abort(new Error(`The server has not answered for ${String(silenceLimitMs / 1_000)} seconds.`)); }, silenceLimitMs);
  };
  heard();
  try {
    const response = await globalThis.fetch(input, { ...init, signal: silence.signal });
    if (response.body === null) {
      clearTimeout(timer);
      return response;
    }
    heard();
    const body = response.body.pipeThrough(new TransformStream<Uint8Array<ArrayBuffer>, Uint8Array<ArrayBuffer>>({
      transform: (part, answer) => {
        heard();
        answer.enqueue(part);
      },
      flush: () => { clearTimeout(timer); },
    }), { signal: silence.signal });
    return new Response(body, response);
  } catch (error: unknown) {
    clearTimeout(timer);
    throw error;
  }
};
