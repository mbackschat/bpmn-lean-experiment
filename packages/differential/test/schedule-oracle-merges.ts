/**
 * The schedule oracle's shapes in which lines of work merge within one closure and more work follows the merge, the places at which
 * K5b's merge lemma fell (PF61, docs/kernel/k5b/PILOT-FINDINGS-LEDGER.md):
 *
 * - **fed**: one Signal resumes two catches of one inner join, and a parallel loop follows the join;
 * - **again**: a Sub-Process is left and entered again, by a way back or by a second token;
 * - **armed**: a boundary is armed and taken by a Signal its own host throws, at one level or two.
 *
 * The User Task `U` starts the closure. The merge lies at the root, in a Sub-Process or in each instance of a loop. A line inside it, the
 * work after it and one or two waits outside it write, throw a second Signal or do nothing, so that two of them may meet. No way
 * back is taken twice and no Signal wakes its own thrower again, so every closure ends without the step bound.
 */
import {
  activity, boundary, catchEvent, end, flow, gateway, hears, literalValue, loop, mapping, scope, start, throwing, throws, userWork, writer,
} from "../../kernel/test/admission-refusal-support.ts";

import { Drawing, begun, command, completed } from "./schedule-oracle-occurrences.ts";
import { distinctShapes } from "./schedule-oracle-results.ts";
import type { Shape } from "./schedule-oracle-shapes.ts";
import { lastClosure, waitsAfter, type Stimulus } from "./schedule-oracle.ts";

type Json = Record<string, unknown>;

export const mergeKinds = ["fed", "again", "armed"] as const;
export type MergeKind = typeof mergeKinds[number];
export type MergeShape = Shape & Readonly<{ kind: MergeKind }>;

const exclusive = (candidates: string[], fallback: string | null): Json => ({ exclusive: { candidates, default: fallback } });
const list: Json = { name: "items", value: { kind: "list", value: ["i0", "i1"].map((value) => ({ kind: "string", value })) } };

function merges(draw: Drawing): MergeShape {
  const { elements } = draw;
  const add = (...drawn: Json[]): void => { elements.push(...drawn); };
  const one = <T>(...of: readonly T[]): T => of[draw.rand(of.length)]!;
  const path = (...ids: string[]): void => { for (const [index, id] of ids.slice(1).entries()) draw.lead(ids[index]!, id); };
  let count = 0;
  const fresh = (prefix: string): string => `${prefix}${String((count += 1))}`;
  /** One step from `from` to `to`, or to an End of its own; `names` are what it may write. */
  const work = (from: string, to: string | null, around: string | null, quiet = false): string => {
    const id = fresh("N");
    const kind = quiet ? one("pass", "pass", "pass", "wait", "throw", "write") : one("write", "write", "throw", "pass", "wait");
    const done = to ?? `${id}e`;
    if (to === null) add(end(done, "none", around));
    const name = one("x", "y", "z");
    if (kind === "write") { const [parts, inner] = writer(id, name, id, around); add(...parts); draw.flows.push(...inner); }
    else if (kind === "wait") add(activity(id, userWork(), {}, around));
    else add(throwing(id, kind === "throw" ? throws("C") : "none", around));
    path(from, id, done);
    return kind === "write" ? `W(${name})` : kind;
  };
  /** A Sub-Process `id` in `around` whose lines `lines` begin beside each other, each given the element it leads from. */
  const split = (id: string, around: string | null, env: Json, lines: ReadonlyArray<(from: string) => string>): string => {
    add(scope(id, "embedded", {}, env, around), start(`${id}s`, null, [], id));
    if (lines.length === 1) return lines[0]!(`${id}s`);
    add(gateway(`${id}k`, "parallel", {}, id)); path(`${id}s`, `${id}k`);
    return lines.map((line) => line(`${id}k`)).join(" || ");
  };
  /** A line of its own in `around`; one whose twin runs beside it, in a loop or after a join two lines reach, is drawn `quiet`, since admission refuses most others. */
  const ending = (around: string, quiet = false) => (from: string): string => work(from, null, around, quiet);

  const kind = mergeKinds[draw.rand(mergeKinds.length)]!;
  const holder = one("root", "root", "Sub-Process", "loop");
  const level = holder === "root" ? null : "O";
  add(start("S"), gateway("F", "parallel"), activity("U", userWork()), end("E"));
  path("S", "F", "U");
  let entry: string;
  let exit: string;
  let told: string;
  if (kind === "fed") {
    // Entered at the start; `U` throws the Signal both catches hear.
    add(throwing("Ut", throws("A")), end("Ue")); path("U", "Ut", "Ue");
    [entry, exit] = ["K", "L"];
    const outer = draw.rand(2) === 0;
    add(gateway("K", "parallel", {}, level), catchEvent("C1", hears("A"), [], level), catchEvent("C2", hears("A"), [], level), gateway("J", "parallel", {}, level));
    path("K", "C1", "J"); path("K", "C2", "J");
    const before = draw.rand(3) === 0 ? work("J", "L", level, true) : (path("J", "L"), "-");
    const body = split("L", level, { multiInstance: loop({ mode: one("parallel", "parallel", "parallel", "sequential"), outputDataItem: null }) }, Array.from({ length: 1 + draw.rand(2) }, () => ending("L", true)));
    let beside = "";
    if (outer) {
      // A third line, of the same Signal or of the loop's, meets the loop at an outer join.
      const heard = one("A", "C");
      add(catchEvent("C3", hears(heard), [], level), gateway("Jo", "parallel", {}, level));
      path("K", "C3"); path("L", "Jo");
      beside = ` || ${heard}->${work("C3", "Jo", level, true)} => J`;
      exit = "Jo";
    }
    told = `(A || A) => J->${before}->loop{${body}}${beside}`;
  } else if (kind === "again") {
    const tokens = draw.rand(3) === 0;
    const looping = draw.rand(4) === 0;
    const lines = Array.from({ length: 1 + draw.rand(2) }, () => ending("P", tokens || looping));
    const nested = draw.rand(3) === 0 ? [(from: string): string => { const inner = split("Q", "P", {}, [ending("Q", tokens || looping), ending("Q", tokens || looping)]); add(end("Qe", "none", "P")); path(from, "Q", "Qe"); return `{${inner}}`; }] : [];
    const env: Json = looping ? { multiInstance: loop({ mode: one("parallel", "sequential"), outputDataItem: null }) } : {};
    const body = split("P", level, env, [...lines, ...nested]);
    if (tokens) {
      add(gateway("K", "parallel", {}, level), gateway("M", exclusive(["M_P"], null), {}, level), activity("Mm", "manual", {}, level));
      path("K", "M"); path("K", "Mm", "M", "P");
      [entry, exit] = ["K", "P"];
    } else {
      // `again` holds `yes` for the first pass, and `R` on the way back makes it `no`.
      const [parts, inner] = [scope("R", "embedded", {}, { outputs: [mapping("again", literalValue({ kind: "string", value: "no" }))] }, level), draw.flows];
      add(gateway("M", exclusive(["M_P"], null), {}, level), gateway("G", exclusive(["G_R"], "G_X"), {}, level), parts, start("Rs", null, [], "R"), end("Re", "none", "R"), throwing("X", "none", level));
      path("M", "P", "G", "X"); path("R", "M"); path("Rs", "Re");
      inner.push(flow("G_R", "G", "R", { simpleBoolean: { body: { stringEquals: { name: "again", value: "yes" } } } }));
      [entry, exit] = ["M", "X"];
    }
    told = `${tokens ? "two tokens" : "back"}->P${env.multiInstance === undefined ? "" : "*"}{${body}}`;
  } else {
    const deep = draw.rand(2) === 0;
    const interrupting = draw.rand(4) !== 0;
    // `Q` throws the Signal its own boundary hears; of two levels, that boundary's path throws the one `P`'s hears.
    const host = deep ? "P" : level;
    const thrown = (from: string): string => { add(throwing("Qt", throws("A"), "Q"), end("Qe", "none", "Q")); path(from, "Qt", "Qe"); return "throw A"; };
    const body = split("Q", host, { boundaries: [boundary("Qb", hears("A"), { interrupting })] }, [thrown, ...(draw.rand(2) === 0 ? [ending("Q")] : [])]);
    told = `Q{${body}}(${interrupting ? "int" : "non"} A)`;
    if (deep) {
      add(scope("P", "embedded", {}, { boundaries: [boundary("Pb", hears("B"))] }, level), start("Ps", null, [], "P"), end("Pe", "none", "P"), throwing("Pt", throws("B"), "P"), end("Pz", "none", "P"));
      path("Ps", "Q", "Pe"); path("Qb", "Pt", "Pz");
      const taken = work("Pb", null, level);
      told = `P{${told}->throw B}(int B->${taken})`;
      [entry, exit] = ["P", "P"];
    } else {
      told += `->${work("Qb", null, level)}`;
      [entry, exit] = ["Q", "Q"];
    }
  }
  const from = kind === "fed" ? "F" : "U";
  if (level === null) path(from, entry);
  else {
    add(scope("O", "embedded", {}, holder === "loop" ? { multiInstance: loop({ mode: one("parallel", "sequential"), outputDataItem: null }) } : {}), start("Os", null, [], "O"), end("Oe", "none", "O"));
    path(from, "O"); path("Os", entry); path(exit, "Oe");
    exit = "O";
  }
  const after = work(exit, "E", null, kind === "fed");
  const watchers = Array.from({ length: kind === "fed" ? draw.rand(3) : 1 + draw.rand(2) }, (_, index) => {
    const heard = one("A", "C", "C");
    const id = `V${String(index)}`;
    add(catchEvent(id, hears(heard))); path("F", id);
    // A wait for `C` throws nothing more, so no Signal goes round.
    const [parts, inner] = writer(`${id}w`, one("x", "y", "z", "v"), id);
    add(...parts, end(`${id}e`)); draw.flows.push(...inner); path(id, `${id}w`, `${id}e`);
    return `${heard}->${String((parts[0]!.scope as { payload: { envelope: { outputs: Array<{ target: string }> } } }).payload.envelope.outputs[0]!.target)}`;
  });
  const tag = `merges ${holder} ${told} then ${after}${watchers.length === 0 ? "" : ` beside ${watchers.join(", ")}`}`;
  const json = draw.json();
  const first = { ...begun, variables: [{ name: "again", value: { kind: "string", value: "yes" } }, list] } as unknown as Stimulus;
  const reached = [first, command({ processInstanceId: "I", elementId: "U", activation: 1 }, { kind: "completeUserTask", values: [] })];
  const next = waitsAfter(json, reached).filter((wait) => wait.userTask !== undefined).map((wait) => [...reached, completed(wait)]);
  return { json, tag, nodes: elements.length, scripted: [reached, ...next], kind };
}

/** `count` distinct models of `seed`. */
export const mergeShapes = (seed: number, count: number, attempts = count * 20): MergeShape[] => distinctShapes(merges, seed, count, attempts) as MergeShape[];

/** Whether the closure `U` starts reaches what `shape` was drawn for: the loop after the inner join, a second entry of `P`, or the taken boundary of a host the closure began. */
export function meets(shape: MergeShape): boolean {
  const closure = lastClosure(shape.json, shape.scripted![0]!);
  if (closure === null) return false;
  const begun = (id: string): number => closure.started.filter((element) => element === id).length;
  switch (shape.kind) {
    case "fed": return begun("L") > 0;
    case "again": return begun("P") > 1;
    case "armed": return begun("Q") > 0 && begun("Qb") > 0;
  }
}
