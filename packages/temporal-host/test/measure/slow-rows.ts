/** PROBE, never merged: what refutes that everybody gets through who is slow and healthy. */
import type { Word } from "./full-rows.ts";

export interface Ending { readonly sentMs: number; /** `null` while it is open. */ readonly endedMs: number | null; readonly kind: string | null }
export interface Slow {
  /** Those who should be through at `untilMs`, as they were then. */
  readonly endings: readonly Ending[];
  /** All of them, as they were at the end. */
  readonly later: readonly Ending[];
  readonly expected: string;
  readonly untilMs: number;
  /** So many at least must have been sent in the time that counts, or nothing was tried. */
  readonly least: number;
  readonly sentInIt: number;
  /** How many times what it needs the slow one could do. */
  readonly times: number;
}
interface Standing { readonly entries: number; readonly children: { readonly ids: readonly [string, string] } | null }
export interface Stood { readonly entries: number; readonly parts: number; readonly largest: number }
/** All that stand in part `id`: one that has divided holds nothing itself and names the two that do (rule 19). */
export async function standingIn(ask: (id: string) => Promise<Standing>, id: string): Promise<Stood> {
  const { entries, children } = await ask(id);
  if (children === null) return { entries, parts: 1, largest: entries };
  const [left, right] = [await standingIn(ask, children.ids[0]), await standingIn(ask, children.ids[1])];
  return { entries: left.entries + right.entries, parts: left.parts + right.parts, largest: Math.max(left.largest, right.largest) };
}
/** One that is open two minutes after the end of the trouble refutes, and so does any that is refused or ends otherwise, whenever that is. */
export function slowWord({ endings, later, expected, untilMs, least, sentInIt, times }: Slow): Word {
  const late = endings.filter(({ endedMs }) => endedMs === null || endedMs > untilMs).length;
  const others = later.filter(({ kind }) => kind !== null && kind !== expected);
  const why = [...late > 0 ? [`Messages open two minutes later: ${String(late)}, limit 0`] : [], ...others.length > 0 ? [`Messages that ended otherwise: ${String(others.length)}, limit 0, such as ${String(others[0]!.kind)}`] : []];
  const untried = [...sentInIt < least ? [`only ${String(sentInIt)} Messages in the time that counts`] : [], ...!(times >= 2 && times <= 4) ? [`the slow one could do ${String(Math.round(times * 10) / 10)} times what it needs`] : []];
  return untried.length > 0 ? { word: "SAYS NOTHING", why: [...untried, ...why] } : { word: why.length > 0 ? "REFUTED" : "NOT REFUTED", why };
}
