import { decodeFindText } from "./find-text.js";

/** The most characters of a place in a list: room for two identities of 1,024 bytes, the longest element ID that a list stores and a name. */
export const maximumListPlaceLength = 8_192;

/** A place in a list at which no page can begin; its message is a sentence for whoever opened the page. */
export class ListPlaceError extends TypeError {
  constructor() {
    super("This page of the list cannot be read any more. Go to its first page.");
    this.name = "ListPlaceError";
  }
}

/** The place after which a page begins, as the page before it gave it. Only who wrote it reads what it says. */
export function decodeListPlace(value: unknown): string {
  if (typeof value !== "string" || value.length > maximumListPlaceLength || !/^[A-Za-z0-9_-]+$/u.test(value)) throw new ListPlaceError();
  return value;
}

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

/**
 * What the address of a list that comes in pages asks for: the entries that match `find`, and those behind the place `after`. `isRepeated` is for a page
 * that is open and asks for the same search again by itself: it gets what it shows as it is now, and what has come to match since only after a while.
 */
export type ListPageQuery = Readonly<{ find?: string; after?: string; isRepeated?: true }>;

const repeatedQuery = "again=true";

/** The address of one page of a list. */
export function listPagePath(path: string, find: string | undefined, after: string | undefined, isRepeated = false): string {
  const found = listPath(path, find);
  const page = after === undefined ? found : `${found}${find === undefined ? "?" : "&"}after=${decodeListPlace(after)}`;
  return isRepeated && find !== undefined ? `${page}&${repeatedQuery}` : page;
}

/** The search, after it the place, and after these that a search is repeated, each at most once; every other query is refused. */
export function decodeListPageQuery(query: string | null, label: string): ListPageQuery {
  if (query === null) return {};
  const parts = query.split("&");
  const find = parts[0]?.startsWith("find=") === true ? parts.shift() : undefined;
  const after = parts[0]?.startsWith("after=") === true ? parts.shift() : undefined;
  const isRepeated = find !== undefined && parts[0] === repeatedQuery && parts.shift() !== undefined;
  if (parts.length > 0) throw new TypeError(`${label} query must contain find and after alone, and ${repeatedQuery} only for a search`);
  return { ...decodeListQuery(find ?? null, label), ...(after === undefined ? {} : { after: decodeListPlace(after.slice("after=".length)) }), ...(isRepeated ? { isRepeated } : {}) };
}
