/** The most characters of one search in a list, counted as Unicode code points. */
export const maximumFindTextLength = 200;

/** A search that is none; its message is a sentence for whoever typed it. */
export class FindTextError extends TypeError {
  constructor(message: string) {
    super(message);
    this.name = "FindTextError";
  }
}

export function decodeFindText(value: unknown): string {
  if (typeof value !== "string" || !value.isWellFormed() || value.trim() === "") throw new FindTextError("A search needs at least one word.");
  const characters = [...value].length;
  if (characters > maximumFindTextLength) {
    throw new FindTextError(`A search takes at most ${maximumFindTextLength} characters, and this one has ${characters.toLocaleString("en-US")}. Use fewer words.`);
  }
  return value;
}

/** The texts of one entry; one that it does not have is `null` or `undefined`. */
export type FoundTexts = readonly (string | null | undefined)[];

/** Tells of the texts of one entry whether each word of `find` occurs in one of them, in whatever case. There is no language of criteria. */
export function findTextMatcher(find: string): (texts: FoundTexts) => boolean {
  const words = findTextWords(find);
  return (texts) => missingWords(words, texts).length === 0;
}

/** The words of a search in the form in which `missingWords` compares them. */
export function findTextWords(find: string): readonly string[] {
  return comparable(find.trim()).split(/\s+/u);
}

/** The line break between the texts is white space, which no word of a search has, so none is found across two texts. */
const betweenTexts = "\n";

/**
 * The texts of an entry as one that is stored beside it, where the same words are found that `missingWords` finds in `texts`. A search reads it of
 * every entry that somebody may see, so a text that comes twice is stored once.
 */
export function storedFindText(texts: FoundTexts): string {
  return [...new Set(texts.flatMap((text) => text === null || text === undefined ? [] : [storable(comparable(text))]))].map((text, index) => index === 0 ? text : `${betweenTexts}${text}`).join("");
}

/** The words of a search as they are compared with a text of `storedFindText`. */
export function storedFindWords(find: string): readonly string[] {
  return findTextWords(find).map(storable);
}

/** Those of `words` that occur in none of `texts`. */
export function missingWords(words: readonly string[], texts: FoundTexts): readonly string[] {
  const searched = texts.flatMap((text) => text === null || text === undefined ? [] : [comparable(text)]);
  return words.filter((word) => !searched.some((text) => text.includes(word)));
}

function comparable(text: string): string {
  return text.normalize("NFC").toLowerCase();
}

/** PostgreSQL takes neither the character of code 0 in a text nor half of a pair, and an identity or a business key can have the first. */
function storable(text: string): string {
  return text.toWellFormed().replaceAll("\0", "\uFFFD");
}
