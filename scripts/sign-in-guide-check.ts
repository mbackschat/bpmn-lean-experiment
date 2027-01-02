/** The check that the sign-in guide has an operator run in their browser, taken out of the guide as it is printed there. */
import { printedBlocks } from "./backup-guide-commands.ts";

export const guide = new URL("../docs/SIGN-IN-GUIDE.md", import.meta.url);

/** The page's own way to its address, as the console of a browser has it. */
export type BrowserFetch = (path: string, options?: RequestInit) => Promise<Response>;

/** Reads the text once. What it returns runs it with the `fetch` of one browser and answers the lines that it prints. */
export async function readPrintedCheck(): Promise<(fetch: BrowserFetch) => Promise<readonly string[]>> {
  const [text] = await printedBlocks(guide, "From a browser, signed in", "js");
  const start = new Function("fetch", "console", `return ${text!}`) as (fetch: BrowserFetch, console: Readonly<{ log: (line: string) => void }>) => Promise<void>;
  return async (fetch) => {
    const lines: string[] = [];
    await start(fetch, { log: (line) => { lines.push(line); } });
    return lines;
  };
}

/** The `fetch` of a browser in which `person` is signed in at `origin`: it adds the cookie, and with a change the address of the page. */
export function browserOf(origin: string, person: string): BrowserFetch {
  return async (path, options = {}) => {
    const headers = new Headers(options.headers);
    headers.set("cookie", `signed-in=${encodeURIComponent(person)}`);
    headers.set("sec-fetch-site", "same-origin");
    if (!["GET", "HEAD"].includes(options.method ?? "GET")) headers.set("origin", origin);
    return await fetch(new URL(path, origin), { ...options, headers, signal: AbortSignal.timeout(20_000) });
  };
}
