import { decodeFindText } from "./find-text.js";

/** The address of a list, with `find` only for its entries that match. */
export function listPath(path: string, find: string | undefined): string {
  return find === undefined ? path : `${path}?find=${encodeURIComponent(decodeFindText(find))}`;
}

/** The one search that the address of a list may carry; every other query is refused. */
export function decodeListQuery(query: string | null, label: string): Readonly<{ find?: string }> {
  if (query === null) return {};
  if (!query.startsWith("find=") || query.includes("&")) throw new TypeError(`${label} query must contain find alone`);
  let find: string;
  try {
    find = decodeURIComponent(query.slice("find=".length));
  } catch {
    throw new TypeError(`${label} query find has malformed URI encoding`);
  }
  return { find: decodeFindText(find) };
}
