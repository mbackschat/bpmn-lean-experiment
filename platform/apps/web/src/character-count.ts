/** `count` characters in words, as in "1 more character" and "1,204 characters". */
export function characters(count: number, more = ""): string {
  return `${count.toLocaleString("en-US")} ${more}${count === 1 ? "character" : "characters"}`;
}
