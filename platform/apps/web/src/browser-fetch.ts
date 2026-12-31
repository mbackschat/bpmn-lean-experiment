import { webBuildHeaderName, webBuildMetaName } from "@bpmn-lean/platform-contracts";

/**
 * How long a reading may stay without a sign of the server. The server gives every answer, also that it has none, within 30 seconds
 * (`defaultAnswerLimitMs` in its `http-adapter.ts`), and the rest is for the way.
 */
const silenceLimitMs = 45_000;

let answeredByOtherBuild = false;
const watchers = new Set<() => void>();

/**
 * Whether an answer came from a server with another web build than this page's. Once so, it stays so: the page is as old as it
 * is until it is loaded anew, whatever later answers say.
 */
export const otherWebBuild = {
  seen: (): boolean => answeredByOtherBuild,
  watch: (changed: () => void): (() => void) => {
    watchers.add(changed);
    return () => { watchers.delete(changed); };
  },
};

/** Typed by hand, since tests also use this module where the types of a browser are absent, and there is no page there. */
type PageWithTag = Readonly<{ document?: Readonly<{ querySelector: (selector: string) => Readonly<{ getAttribute: (name: string) => string | null }> | null }> }>;

function compareWebBuild(answer: Response): void {
  if (answeredByOtherBuild) return;
  const answered = answer.headers.get(webBuildHeaderName);
  if (answered === null) return;
  const own = (globalThis as typeof globalThis & PageWithTag).document?.querySelector(`meta[name="${webBuildMetaName}"]`)?.getAttribute("content");
  if (!own || own === answered) return;
  answeredByOtherBuild = true;
  for (const changed of watchers) changed();
}

/**
 * The page's one way to the server. A reading that hears nothing for so long is ended, and so fails. A connection that dies without a
 * word, as when a laptop changes networks, else leaves it open for good, and whoever waits for it neither asks again nor tells that
 * what is shown is old. The limit is one of silence, so a long answer on a slow line arrives.
 * A reading also ends when the signal it was handed says so, and then fails with that signal's reason.
 *
 * Whatever is no reading waits as long as the browser does: ending a claim or an action here would only leave open what became of it.
 */
export const browserFetch: typeof fetch = async (input, init) => {
  if ((init?.method ?? "GET") !== "GET") {
    const answer = await globalThis.fetch(input, init);
    compareWebBuild(answer);
    return answer;
  }
  const silence = new AbortController();
  // Whichever ends the reading first gives the reason, so the caller's own end is never told as silence.
  const end = init?.signal ? AbortSignal.any([init.signal, silence.signal]) : silence.signal;
  let timer: ReturnType<typeof setTimeout> | undefined;
  const heard = (): void => {
    clearTimeout(timer);
    // A part may still pass the pipe after the end, and would leave a limit that nobody waits for.
    if (!end.aborted) timer = setTimeout(() => { silence.abort(new Error(`The server has not answered for ${String(silenceLimitMs / 1_000)} seconds.`)); }, silenceLimitMs);
  };
  end.addEventListener("abort", () => { clearTimeout(timer); });
  heard();
  try {
    const response = await globalThis.fetch(input, { ...init, signal: end });
    compareWebBuild(response);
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
    }), { signal: end });
    return new Response(body, response);
  } catch (error: unknown) {
    clearTimeout(timer);
    throw error;
  }
};
