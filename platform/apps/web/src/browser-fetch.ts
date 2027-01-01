import { PublicApiErrorCode, pagePersonHeaderName, personHeaderName, webBuildHeaderName, webBuildMetaName } from "@bpmn-lean/platform-contracts";

import { NotAdmittedError, SignInHindranceKind, pagePerson } from "./page-person.ts";
import type { PagePerson } from "./page-person.ts";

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
 * Lets through what the platform answered this page's person, and fails where it took nothing because of who is signed in, so that no
 * part of the page shows another person's answer or takes the end of a sign-in for an open outcome.
 *
 * A gateway answers for nobody with a 401 of its own or leads to its page. That redirect is not followed (`redirect: "manual"`):
 * another address would refuse the page, and the gateway's own would answer something else than was asked for.
 */
async function requireAdmitted(answer: Response, person: PagePerson, isChange: boolean): Promise<void> {
  if (answer.type === "opaqueredirect" || answer.status === 401) {
    person.hindered({ kind: SignInHindranceKind.Ended });
    throw new NotAdmittedError(isChange ? "This did nothing, because your sign-in has ended. Sign in in a new tab, then send it again." : "Your sign-in has ended.");
  }
  const error = answer.status === 403 || answer.status === 409 ? await errorOf(answer) : null;
  if (error?.code === PublicApiErrorCode.PersonNotNamed) {
    const message = String(error.message);
    person.hindered({ kind: SignInHindranceKind.NotNamed, message });
    throw new NotAdmittedError(isChange ? `This did nothing. ${message}` : message);
  }
  const named = answer.headers.get(personHeaderName);
  if (named !== null) person.named(named);
  // Any other answer to a change says what became of it, under whichever name, and nobody may be told that it did nothing.
  if (isChange ? error?.code === PublicApiErrorCode.PersonChanged : isForOther(person)) throw notForThisPage(isChange);
}

const isForOther = (person: PagePerson): boolean => person.state().hindrance?.kind === SignInHindranceKind.OtherPerson;

const notForThisPage = (isChange: boolean): NotAdmittedError =>
  new NotAdmittedError(`${isChange ? "This did nothing, because this" : "This"} page was not opened for the person who is signed in now.`);

/** What an answer of the platform says that is an error, `null` for one of something in between. */
async function errorOf(answer: Response): Promise<Readonly<{ code?: unknown; message?: unknown }> | null> {
  const body: unknown = await answer.clone().json().catch(() => null);
  return (body as Readonly<{ error?: Readonly<{ code?: unknown; message?: unknown }> }> | null)?.error ?? null;
}

/**
 * The way of a page that was opened for `person` to the server. Once another one is signed in it sends nothing any more, except
 * where it `asksWhoever` is signed in.
 */
export function createBrowserFetch(person: PagePerson, asksWhoever = false): typeof fetch {
  return async (input, init) => {
    const isChange = (init?.method ?? "GET") !== "GET";
    if (!asksWhoever && isForOther(person)) throw notForThisPage(isChange);
    if (!isChange) return await readUnlessSilent(input, init, person);
    const headers = new Headers(init?.headers);
    const opened = person.state().person;
    // The server compares it with who is signed in when the change arrives, which no earlier answer can tell.
    if (opened !== null) headers.set(pagePersonHeaderName, opened);
    const answer = await globalThis.fetch(input, { ...init, headers, redirect: "manual" });
    compareWebBuild(answer);
    await requireAdmitted(answer, person, isChange);
    return answer;
  };
}

/**
 * The page's one way to the server, which takes no answer that was made for another person than the page's.
 *
 * Whatever is no reading waits as long as the browser does: ending a claim or an action here would only leave open what became of it.
 */
export const browserFetch: typeof fetch = createBrowserFetch(pagePerson);

/** Asks the server also where somebody else is signed in, to learn when the page's own person is back. */
export const readWhoeverIsSignedIn: typeof fetch = createBrowserFetch(pagePerson, true);

/**
 * A reading that hears nothing for so long is ended, and so fails. A connection that dies without a word, as when a laptop changes
 * networks, else leaves it open for good, and whoever waits for it neither asks again nor tells that what is shown is old. The limit
 * is one of silence, so a long answer on a slow line arrives.
 * A reading also ends when the signal it was handed says so, and then fails with that signal's reason.
 */
async function readUnlessSilent(input: Parameters<typeof fetch>[0], init: RequestInit | undefined, person: PagePerson): Promise<Response> {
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
    const response = await globalThis.fetch(input, { ...init, signal: end, redirect: "manual" });
    compareWebBuild(response);
    await requireAdmitted(response, person, false);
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
    // Whoever gets no answer reads the rest of it no more either.
    silence.abort(error);
    throw error;
  }
}
