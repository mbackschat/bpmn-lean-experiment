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

/** Tells of the texts of one entry whether each word of `find` occurs in one of them, in whatever case. There is no language of criteria. */
export function findTextMatcher(find: string): (texts: readonly (string | null | undefined)[]) => boolean {
  const words = comparable(find.trim()).split(/\s+/u);
  return (texts) => {
    const searched = texts.flatMap((text) => text === null || text === undefined ? [] : [comparable(text)]);
    return words.every((word) => searched.some((text) => text.includes(word)));
  };
}

function comparable(text: string): string {
  return text.normalize("NFC").toLowerCase();
}
