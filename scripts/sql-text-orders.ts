/**
 * Finds where a statement sorts by a text that it made of a number. In PostgreSQL a bare name after `ORDER BY` is first a column of the
 * answer, and `sent_at::text` is given out as `sent_at`: then "10" comes before "9", and no index serves the order.
 *
 * It reads the select list of the very `SELECT` that the order belongs to, so the same name in another statement or a subselect raises no
 * alarm. It does not see an order or a list that a function builds, nor a number made text by another function than a cast.
 */
export function textOrders(path: string, source: string, imported: ReadonlyMap<string, string> = new Map()): string[] {
  const parts = new Map([...imported, ...sqlParts(source)]);
  let sql = source;
  // A part may itself name parts. None adds a line, so that what is found keeps its place.
  for (let depth = 0; depth < 3; depth += 1) sql = sql.replaceAll(/\$\{(\w+)\}/gu, (written, name: string) => parts.get(name)?.replaceAll(/\s+/gu, " ") ?? written);
  return [...sql.matchAll(/\bORDER\s+BY\b/giu)].flatMap(({ 0: words, index }) => {
    const list = selectListBefore(sql, index);
    if (list === null) return [];
    const order = sql.slice(index + words.length, endOf(sql, index + words.length, /(?:[;`"]|\b(?:LIMIT|OFFSET|FETCH|FOR|UNION)\b)/iuy));
    return splitAtCommas(order).some((item) => {
      // Anything but a bare name or a number of a column is an expression, in which a name is the stored column.
      const wanted = /^\s*(\w+)(?:\s+(?:ASC|DESC))?(?:\s+NULLS\s+(?:FIRST|LAST))?\s*$/iu.exec(item)?.[1];
      return wanted !== undefined && (/^\d+$/u.test(wanted) ? list[Number(wanted) - 1]?.isText : list.some(({ name, isText }) => isText && name === wanted));
    }) ? [`${path}:${String(sql.slice(0, index).split("\n").length)}`] : [];
  });
}

/** The parts of statements that a file names, as `columns`, for the files that take them from it. */
export function sqlParts(source: string): ReadonlyMap<string, string> {
  return new Map([...source.matchAll(/\bconst (\w+)(?:: string)? = (["`])([^]*?)\2;/gu)].map(([, name = "", , text = ""]) => [name, text]));
}

type Output = Readonly<{ name: string | undefined; isText: boolean }>;

/** What the `SELECT` gives out to which an order at `index` belongs, `null` where there is none, as in a window. */
function selectListBefore(sql: string, index: number): readonly Output[] | null {
  let depth = 0;
  for (let at = index - 1; at >= 0; at -= 1) {
    const sign = sql[at]!;
    if (")]}".includes(sign)) depth += 1;
    else if ("([{".includes(sign)) depth -= 1;
    if (depth < 0 || (depth === 0 && "`;".includes(sign))) return null;
    if (depth > 0 || !/^SELECT\b/iu.test(sql.slice(at, at + 7)) || /\w/u.test(sql[at - 1] ?? "")) continue;
    return splitAtCommas(sql.slice(at + 6, endOf(sql, at + 6, /\bFROM\b/iuy))).map(outputOf);
  }
  return null;
}

function outputOf(item: string): Output {
  const { value = "", alias } = /^\s*(?:DISTINCT\s+|ALL\s+)?(?<value>[^]*?)(?:\s+AS\s+"?(?<alias>\w+)"?)?\s*$/iu.exec(item)?.groups ?? {};
  const type = String.raw`(?:text|varchar|character\s+varying)(?:\s*\(\d+\))?\s*`;
  const isText = new RegExp(`::\\s*${type}$`, "iu").test(value) || new RegExp(`^CAST\\s*\\([^]*\\sAS\\s+${type}\\)$`, "iu").test(value);
  return { name: alias ?? /^(?:CAST\s*\(\s*)?(?:\w+\.)*(\w+)/iu.exec(value)?.[1], isText };
}

/** Where `stop` first stands outside all brackets that open after `from`, or the bracket closes that stood open there. */
function endOf(sql: string, from: number, stop: RegExp): number {
  let depth = 0;
  for (let at = from; at < sql.length; at += 1) {
    const sign = sql[at]!;
    stop.lastIndex = at;
    if (depth === 0 && (")]}".includes(sign) || stop.test(sql))) return at;
    if ("([{".includes(sign)) depth += 1;
    else if (")]}".includes(sign)) depth -= 1;
  }
  return sql.length;
}

function splitAtCommas(sql: string): readonly string[] {
  const items: string[] = [];
  for (let at = 0; at <= sql.length;) {
    const end = endOf(sql, at, /,/uy);
    items.push(sql.slice(at, end));
    at = end + 1;
  }
  return items;
}
