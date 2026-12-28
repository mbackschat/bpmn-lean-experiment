// The schedules between a few process instances, their population's ingress and one registry shard, searched completely
// within small numbers. No Temporal, no kernel, no product code.
//
// What it leaves out, all in this place. A schedule that needs one of these is not searched, and "no fault" says nothing of it.
//  1. The Worker: its Activity places, its Task Queues, an Activity that waits for another one, and one that is cancelled or abandoned.
//  2. An effect whose handler itself waits for the population, and so for the ingress.
//  3. An instance whose Workflow Tasks fail for good without closing it, a step that is held for want of room instead of halting
//     the instance, Temporal's Reset, and a Query with its own defects.
//  4. Time: pauses between attempts, and who comes first at a place again and again, but for one thing: a new command that
//     overtakes the oldest Signals refused for want of room (rule 9, `overtaken`). The stamps by which the shard tells what is
//     old are not counted: a step marks what was handed out before the name it forgets. Rule 7 counts only a round in which everything possible happens.
//  5. Sizes: bytes, pages and the counts of entries and keys are one switch, "no room", for every instance alike.
//  6. More than three instances, more than one shard, more than three addresses, and a scan: who receives a Signal is given, not
//     looked up, so a wrong entry shows by rule 6 alone.
//  7. Under `sends` the shard's own memory of Update IDs, which would only hide a copy, except where `marks` is not "all".
//  8. A registration the shard refuses for another reason than room, such as an identity another instance holds.
//  9. Which Run of a Workflow ID a caller asks for its revision, and callers who stop asking.
// 10. A Workflow ID used again, but for the entry an earlier instance left at the shard above the names of the new one (`stale`).
//     Of a replay only this: it may compute a later name. That Temporal stops a replay that orders something else is not here.
// 11. That one Activity both delivers and brings the registration: here these are two steps, and either answer may be lost.
// Run: node protocol-model.ts <variants> <situations> [seconds] [brief].
//
// A state is plain data; `edges` gives every next one. A step of a Workflow that needs nothing from outside is taken at
// once (`rest`), as one Workflow Task takes it. An Activity is `act`, or the ingress's action: under way (`ans` null), or
// answered at the other side and not yet heard. A Run has no number: what belongs to one Run is emptied when it ends, so
// Runs without progress show as a cycle. Of a visited state only its digest is kept.
import { createHash } from "node:crypto";
import { closeSync, mkdtempSync, openSync, readFileSync, rmSync, writeSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { deflateRawSync, inflateRawSync } from "node:zlib";

interface Step {
  id: string; by: "caller" | "effect" | "timer" | "start"; a?: number; throws?: boolean; ends?: boolean; fails?: boolean;
  /** The instance it belongs to. */
  k?: number;
  /** A caller told that its Signals are owed asks again until it hears "committed". */
  insists?: boolean;
}
/** `a`, the waits of an instance, is a set of addresses, one bit each. */
const addresses = [1, 2, 4] as const;
/** Who receives a Signal, and what the delivery does there; `start`: the delivery starts the instance. */
interface Receiver { to: number; a?: number; throws?: boolean; start?: boolean }
interface Rules {
  /** A full ingress remembers an offer for its Run and says so, or refuses it; `fence`: refuses, but takes no command before. */
  offer: "defer" | "refuse" | "fence";
  /** What W's Run waits for before it ends, beside its effects. */
  end: "all" | "registration" | "nothing";
  /** A caller still waiting then: holds the Run; is told "not confirmed" and repeats; is kept in the carry; is told its Signals are owed. */
  caller: "hold" | "unconfirmed" | "carry" | "owed";
  /** A caller waits for the Signals up to its own commit only, not for later ones. */
  own: boolean;
  /** W's registration passes the ingress's fence, up to the server's own limit. */
  regPasses: boolean;
  /** The settlement: an Update of W, or a Temporal Signal, which no Update limit refuses. */
  settle: "update" | "signal";
  /** Change 1. A Run of the ingress that takes no more leaves its action to the next one, which repeats it. */
  leaves: boolean;
  /** Change 2. A performed hand-off of a closed W leaves a record of its own. */
  closedRecord: boolean;
  /** Change 3. An address set the shard does not hold is written only if W, asked, still waits so. The shard takes nothing else of W, and does not end its Run, between asking and writing. */
  verify: boolean;
  /** Change 4. A W halted by a refused registration withdraws all the same. */
  withdraws: boolean;
  /** What lets a Run end: anything it took, or news only (and a full Run in which nobody waits). */
  progress: "any" | "news";
  /** Change 5. The hand-overs of a closed or later Run tell whether its Signals were accepted. */
  honest: boolean;
  /** A proposal, no part of version 7: an action left to the next Run keeps its reach, so its answer still hands the registration over. */
  keepsReach: boolean;
  /** A proposal, no part of version 7: a registration that comes due does not wait behind an offer under way; the offer is dropped and made again after it. */
  regFirst: boolean;
  /** Which of its reports W's main loop awaits before it applies the next effect or Timer: today's code awaits all (`reportPopulation`). */
  awaits: "none" | "registration" | "all";
  // Known faults, put back to see that the model finds them.
  /** The ingress makes a registration whatever reach its answer was for (before fdc5965b2). */
  anyReach: boolean;
  /** W keeps the registry's last acknowledgement beside a hand-over (before fdc5965b2). */
  keepsAck: boolean;
  /** W's delivery ledger does not cross into the next Run. */
  forgetsDeliveries: boolean;
  /** The ingress refuses the registration of the instance its own action waits for, whose answer waits for it (before 8ba90c733). */
  answerWaits: boolean;
  /** The ingress's next Run goes on after the receivers of the last one as if all were reached. */
  losesPlace: boolean;
  /** A population start nobody asked about leaves no evidence (before c9d9c789c). */
  startUnkept: boolean;
  /** A start counts as confirmed in every Run but the first, as today's code has it. */
  startByKind: boolean;
  /**
   * W names what it hands out for the registry by the revision at which its waits last changed, a halt included; the
   * registry orders by it, asks W whether it is still the present one, and answers for it: written, refused, or not held.
   * Only an answer for the present one counts at W, and only until one was heard. Without it a registration is named by
   * W's revision and compared by its addresses, and one that was not written is answered as if it were.
   */
  numbers: boolean;
  /** An answer that decides nothing, given when the shard's question ran out, is asked again under a new Update ID; without it the first answer stands for the Run. */
  renews: boolean;
  /** Who told that its Signals are owed asks for the revision of its commit; without it the input is sent again. */
  settles: boolean;
  /** What a delivery to W throws while W still owes older Signals: performed within the action under way, or owed behind them. */
  nested: "inside" | "behind";
  /** An effect or Timer whose Signals find no room beside those W still owes: W halts, it waits, or it waits and does not keep W's Run from ending, whose next one is handed the result. */
  arrival: "halts" | "waits" | "carried";
  /** Whose registration passes the fence besides any while the Run takes more: the one the action under way waits for (`passes` false: none). */
  target: boolean;
  /** While the ingress cannot carry its action, others leave it the Updates that the receivers ahead need. */
  shares: boolean;
  /**
   * W has its shard read it, past the ingress, and so has the ingress after a delivery that changed W's waits: the shard
   * reads W's present waits and their name, writes them and answers for that name. One read of an instance at a time.
   */
  direct: boolean;
  /** Today's cure: a refusal halts W only if it speaks of the last registration handed over and nothing as new stands. */
  landed: boolean;
  /** An oracle, no rule: a refusal counts from the moment the shard decided it, whoever heard it. */
  firstVerdict: boolean;
  /** A planted fault: the question that ran out may still write. */
  lateWrites: boolean;
  /** A planted fault: who asks for its revision is not made to wait for the registration. */
  settlesEarly: boolean;
  /** Planted: W answers the shard's question by its addresses alone; W halts for any refusal it is told of. */
  asksContent: boolean; anyRefusal: boolean;
  /** Planted: the ingress goes on after a delivery though the registry was refused what it opened. */
  goesOn: boolean;
  /**
   * W sends its addresses with their name straight to its shard, and the ingress brings what a delivery's answer handed it
   * there itself. The shard takes the higher name; "current" says that this one stands, "later" that a later one does. Refused, the ingress asks again.
   */
  sends: boolean;
  /** What the shard remembers beside its entries: nothing, the name it refused, or also the name of a withdrawal. Its next Run is handed it. */
  marks: "none" | "refusals" | "all";
  /** Planted: having forgotten a name, the shard takes what was handed out before; otherwise it says "old" to that and writes nothing. */
  forgetsBlindly: boolean;
  /** Planted: W's clock stands still, and W gives the same name twice for different waits. */
  stands: boolean;
  /** Planted: after "old" the ingress goes on as well when W's waits have another first name than the one it was handed. */
  changedWaits: boolean;
  /** Planted: W takes "a later one stands" for an acknowledgement of its own waits. */
  laterHolds: boolean;
  /** Planted: the ingress goes on when a later one stands, without asking W whether that one is of its present waits. */
  laterPasses: boolean;
  /** Under `fence`: as soon as there is room the ingress takes up what it remembers, whether its instance is open or closed. */
  takesUp: boolean;
  /** An oracle: no new command is taken before the oldest Signals that were refused for want of room; the next oldest may be overtaken. */
  keepsPlace: boolean;
  /** Planted: "held" is taken for whatever the ingress asked about, under `direct` the read it joined, under `sends` any entry. */
  anyHeld: boolean;
}
interface Case {
  name: string; rules: Rules; steps: Step[];
  /** W: callers' limit and the server's; ingress: others' limit and the server's; queue room; ledgers. */
  wCallers: number; wServer: number; iOthers: number; iServer: number; room: number; wLedger: number;
  /** Other traffic at the ingress; deliveries to W, each leaving W at waits `dA`. */
  plain: number; deliveries: number; dA: number;
  terms: number; late: number; losses: number; evicts: number; iRolls: number; sRolls: number;
  /** Answers to Activities that are lost, whereupon the attempt is repeated. */
  drops: number;
  /** The shard has no room for a new entry until it is freed. */
  noKeys: boolean; always: boolean; commands: boolean;
  /** A delivery is an attempt of its own with W's ledger behind it, `dLedger` entries long; otherwise it is taken and answered at once. */
  exact: boolean; dLedger: number;
  /** Questions of the shard that run out; receivers an action may have ahead for the ingress to carry it; registrations of strangers. */
  timeouts: number; carries: number; strangers: number;
  /** How often the shard may forget names to keep its room, and how often a clock behind the others' gives a name that is old at once. */
  /** The name under which the shard still holds the waits at 4 of an earlier instance with this Workflow ID, 0 for none. */
  stale: number;
  forgets: number; behind: number;
  /** How often W is replayed and computes a later name for the waits it named already. */
  replays: number;
  /** Batches of Signals W has room for. */
  wRoom: number;
  /** An entry that would grow is refused as well while there is no room, and the old one stays. */
  grows: boolean;
  /** The ingress tells W of a refusal by an Update of its own, which takes time; otherwise at once. */
  notices: boolean;
  /** How many instances there are, those that a start has yet to make, those that may be terminated, and who receives the Signals of each. */
  chains: number; unborn: number[]; mortal: number[]; receivers: Receiver[][];
}

type Verdict = "committed" | "failed" | "owed" | "rejected";
/** What the registry says of a registration; `unheld`: it was not written, and the registry holds nothing of W by it. */
type Said = "current" | "later" | "refused" | "unheld" | "old";
/** A registration to make; `true`: the shard has forgotten a name since this was handed out. */
type Due = [r: number, a: number, old?: true];
interface Act { t: "reg" | "off"; old?: true; /** Under `sends`: the revision of the waits it carries. */ of?: number; r: number; a: number; ans: null | Said | "undecided" | "accepted" | "deferred" | "noted"; dirty: boolean }
interface Emit { r: number; st: 0 | 1 | 2 }
interface Handler { x: string; v: Verdict; r: number }
/** What a delivery did: the revision it reached and whether it threw. */
type Taken = [id: string, r: number, thr: boolean];
interface W {
  /** 0: nobody started it, 1: started and without a Workflow Task, 2: it runs or ran. */
  born: 0 | 1 | 2; killed: boolean;
  open: boolean; ended: boolean; halt: boolean; r: number; a: number; since: number;
  /** What the registry holds as W knows it: acknowledged addresses, -1 for not known. */
  reg: number; act: Act | null; emits: Emit[]; n: number; took: boolean; eff: string[];
  hs: Handler[]; inputs: [string, number][]; owed: Handler[];
  /** This Run only: Updates by caller answered or open, revisions told and settled, and what it was handed. */
  here: [string, Verdict | null, number][]; told: number[]; settled: number[];
  /** The deliveries it remembers, and the first answers of this Run's: what each handed over, and whether an earlier reach asked for it. */
  dl: Taken[]; hereD: { id: string; r: number; thr: boolean; reg: Due | null; stale: boolean }[];
  /** Whether nothing was owed once since the start committed; the start's outcome when a population started it. */
  sure: boolean; start: Taken | null;
  /** An earlier reach asked for its start. */
  startStale: boolean;
  base: { r: number; emits: Emit[]; inputs: [string, number][]; owed: Handler[]; dl: Taken[] };
  // Beside W: the registry's entry, what the ingress's Run and the shard's Run remember of its registrations.
  /** `left`: an entry of an earlier instance, which like that of a terminated one stays until a hand-off to it is refused. */
  shard: null | { r: number; a: number; left?: true }; seen: string[]; last: null | { r: number; a: number; v: Said };
  /** A registration refused at the shard whose verdict W has not heard. */
  unheard: number;
  /** Under `verify`: the registration the shard asks W about, who made it, and W's answer. */
  ask: null | { r: number; a: number; by: "W" | "delivery" | "late"; yes: boolean | null };
  /** The newest revision whose delivery the ingress has done with, so that a later command counts on its waits. */
  knows: number;
  /** Under `landed`, this Run only: the revision last handed over, and the latest it was told stands. */
  gone?: number; stands?: number;
  /** What the shard remembers of W beside the entry (`marks`). */
  mark?: { r: number; refused: boolean };
  /** The revision at which each of the present addresses was opened, 0 for one that is not waited at. */
  op: number[];
  /** Under `sends`: the name of W's waits, a time that never falls. It rises with every change of them, and when the shard calls it old. */
  nm: number;
  /** The first name of the present waits. */
  nf: number;
  /** Under `changedWaits`: that name as W itself computes it, which a replay raises. */
  own?: number;
  /** The shard has forgotten a name no earlier than `nm`, so whoever brings this one is told that it is old. */
  nmOld?: true;
  /** An oracle: the revision of the waits the ingress was last told are held; under `direct` their name, which is the same. */
  held?: number;
}
interface Delivery { id: string; to: number; a: number | null; throws: boolean; start: boolean }
type Item = { t: "e"; r: number } | { t: "c"; x: string } | { t: "p" } | { t: "d"; id?: string };
/** What the ingress's action was answered: a delivery's outcome, `null` where nobody took it, and the registration to make. */
interface Answer { did: { r: number; thr: boolean } | null; reg: Due | null }
interface I {
  n: number; q: Item[]; cur: null | { it: Item; ph: "read" | "do" | "settle"; todo?: Delivery[]; ans?: Answer | null; went?: string[]; all?: string[]; tell?: number; joined?: true; reg?: Due };
  wait: number[]; led: number[]; ids: number[]; rolling: boolean;
  /** Due to end for another reason than its Updates; an action under way, which its Run waits for; begun with an item and no action done yet. */
  due: boolean; doing: boolean; fresh: boolean;
  /** The oldest hand-off it refused under `fence`, 0 for none; carried. */
  noted: number;
  /** Under `keepsPlace`: the oldest hand-off that was refused for want of room and is not accepted yet. One refused while another keeps its place has none. */
  turned?: number;
  /** The registrations whose question ran out in this Run: one asked again under its first name gets that answer again. */
  gave: string[];
}
interface Caller { x: string; s: "idle" | "open" | "again" | "confirm" | "end"; v: Verdict | "uncertain" | null; r: number; cmd: 0 | 1 | 2; known?: true }
type Late = { at: "ingress" | "shard"; t: "reg" | "off"; k: number; r: number; a: number; blind?: true; old?: true } | { at: "W"; t: "ref"; k: number; r: number; a: 0 } | { at: "W"; t: "del"; k: number; r: 0; a: 0; d: Delivery; stale: boolean };
interface State {
  ws: W[]; i: I; keys: boolean; callers: Caller[]; left: string[];
  /** Hand-offs performed, those recorded for closed instances, deliveries applied. A hand-off is its instance times 100 and its revision. */
  perf: number[]; rec: number[]; applied: string[];
  late: Late[];
  plain: number; deliveries: number; terms: number; lates: number; losses: number; evicts: number; iRolls: number; sRolls: number; drops: number; timeouts: number; strangers: number; forgets: number; behind: number; replays: number;
}
interface Edge { to: State; label: string; inner: boolean; roll?: boolean; iroll?: boolean; bad?: string }

const copy = <T>(value: T): T => JSON.parse(JSON.stringify(value)) as T;
const nameOf = (k: number): string => ["W", "V", "U"][k]!;
/** How a hand-off is named: W's by its revision alone. */
const named = (h: number): string => h < 100 ? String(h) : `${nameOf(Math.floor(h / 100))}'s ${String(h % 100)}`;

function begin(c: Case): State {
  const chain = (k: number): W => ({
    born: c.unborn.includes(k) ? 0 : 2, killed: false, open: !c.unborn.includes(k), ended: false, halt: false, r: 0, a: 0, since: 0, reg: 0, act: null, emits: [], n: 0, took: false,
    eff: c.steps.filter((s) => s.by === "effect" && (s.k ?? 0) === k).map((s) => s.id), hs: [], inputs: [], owed: [], here: [], told: [], settled: [],
    dl: [], hereD: [], sure: false, start: null, startStale: false,
    base: { r: 0, emits: [], inputs: [], owed: [], dl: [] },
    shard: c.stale === 0 ? null : { r: c.stale, a: 4, left: true }, seen: [], last: null, unheard: 0, ask: null, knows: 0, op: [0, 0, 0], nm: 0, nf: 0,
  });
  return {
    ws: Array.from({ length: c.chains }, (_, k) => chain(k)),
    i: { n: 0, q: [], cur: null, wait: [], led: [], ids: [], rolling: false, due: false, doing: false, fresh: false, noted: 0, gave: [] },
    keys: !c.noKeys,
    callers: c.steps.filter((s) => s.by === "caller" || s.by === "start").map((s) => ({ x: s.id, s: "idle", v: null, r: 0, cmd: 0 })),
    left: c.steps.filter((s) => s.by === "timer").map((s) => s.id), perf: [], rec: [], applied: [], late: [],
    plain: c.plain, deliveries: c.deliveries, terms: c.terms, lates: c.late, losses: c.losses, evicts: c.evicts, drops: c.drops, iRolls: c.iRolls, sRolls: c.sRolls, timeouts: c.timeouts, strangers: c.strangers, forgets: c.forgets, behind: c.behind, replays: c.replays,
  };
}

const over = (w: W): boolean => w.ended || w.halt;
const due = (w: W): number => over(w) ? 0 : w.a;
const regOwed = (w: W): boolean => w.born === 2 && w.reg !== due(w);
/** Whether the registry has yet to acknowledge what is due, a registration under way included: `populationOwed`. */
const unsettled = (w: W): boolean => regOwed(w) || w.act?.t === "reg";
const full = (c: Case, s: State): boolean => s.i.q.length + (s.i.cur === null ? 0 : 1) >= c.room;

function edges(c: Case, from: State): Edge[] {
  const { rules } = c;
  /** Whether the ingress's own room has no part in W's registration. */
  const past = rules.direct || rules.sends;
  const out: Edge[] = [];
  const stepOf = (id: string): Step => c.steps.find((s) => s.id === id)!;
  const chainOf = (id: string): number => stepOf(id).k ?? 0;

  // W's own Workflow Task.
  const offersDue = (w: W): Emit[] => rules.offer === "defer" ? w.emits.filter((e) => e.st === 0) : w.emits.filter((e) => e.st !== 1);
  /** What a caller waits for: nothing owed to the registry, and every offer answered. */
  const clear = (w: W, r: number, asked: boolean): boolean => (!unsettled(w) || asked && rules.settlesEarly) && !w.emits.some((e) => e.st === 0 && (!rules.own && !asked || e.r <= r));
  const isKnown = (s: State, x: string): boolean => s.callers.find((k) => k.x === x)!.known === true;
  /** The name of what W hands out now. */
  const nameNow = (w: W): number => rules.sends ? w.nm : w.since;
  const handOut = (w: W): number => rules.numbers ? nameNow(w) : w.r;
  const rises = (w: W): void => { if (!rules.stands || w.nmOld || w.nm === 0) w.nm += 1; delete w.nmOld; };
  /** W's waits change at `r`; whatever the registry said was of others. */
  const moves = (w: W, r: number): void => { w.since = r; if (rules.sends) { rises(w); w.nf = w.nm; if (rules.changedWaits) w.own = w.nm; } if (rules.numbers) w.reg = -1; };
  /** A halt takes no revision, so what it withdraws is named by the one that never comes. */
  const halts = (w: W): void => { if (due(w) !== 0) moves(w, w.r + 1); w.halt = true; w.eff = []; };
  const noPlace = (w: W, step: { throws?: boolean }): boolean => step.throws === true && w.emits.length >= c.wRoom;
  const commit = (w: W, step: { a?: number | null; throws?: boolean; ends?: boolean }): number => {
    w.r += 1;
    if (step.a !== undefined && step.a !== null && step.a !== w.a) {
      const before = w.a;
      w.op = addresses.map((bit, k) => (step.a! & bit) === 0 ? 0 : (before & bit) === 0 ? w.r : w.op[k]!);
      w.a = step.a;
      moves(w, w.r);
    }
    if (step.throws) w.emits.push({ r: w.r, st: 0 });
    if (step.ends) { if (w.a !== 0) moves(w, w.r); w.ended = true; w.eff = []; }
    return w.r;
  };
  const tell = (s: State, x: string, v: Verdict): string | undefined => {
    const caller = s.callers.find((k) => k.x === x)!;
    const step = stepOf(x);
    const k = chainOf(x), its = s.ws[k]!;
    if (v === "owed" && rules.settles) caller.known = true;
    Object.assign(caller, v === "owed" && step.insists && its.open ? { s: "again", v: null } : { s: "end", v });
    const late = v !== "committed" || rules.offer === "defer" ? undefined : its.emits.find((e) => e.r <= caller.r && !known(s, k * 100 + e.r) && s.i.noted !== k * 100 + e.r && !s.perf.includes(k * 100 + e.r));
    if (late !== undefined) return `4: ${x} is told "committed" and the Signals of ${late.r} were not accepted`;
    if (v === "rejected" && caller.r > 0) return `4: ${x} is told "rejected" and committed at ${caller.r}`;
    if ((v === "committed" || v === "owed") && step.fails) return `4: ${x} is told "${v}" and committed nothing`;
    return undefined;
  };
  const rest = (s: State): Pick<Edge, "bad" | "roll"> => {
    const { i } = s;
    let bad: string | undefined, roll = false;
    for (const w of s.ws) {
      for (let round = 0; w.open && w.born === 2; round += 1) {
        if (round > 20) throw new Error("W's Workflow Task does not end");
        if (w.act?.t === "off" && !w.emits.some((e) => e.r === w.act!.r)) { w.act = null; continue; }
        if (!w.sure && !unsettled(w) && !w.emits.some((e) => e.st === 0)) w.sure = true;
        const answered = w.hs.filter((h) => clear(w, h.r, isKnown(s, h.x)));
        if (answered.length > 0) {
          for (const h of answered) {
            w.here.find(([x]) => x === h.x)![1] = h.v;
            w.owed = w.owed.filter((o) => o.x !== h.x);
            bad ??= tell(s, h.x, h.v);
          }
          w.hs = w.hs.filter((h) => !answered.includes(h));
          continue;
        }
        const isDue = (rules.progress === "any" ? w.took : w.took || (w.hs.length === 0 && !regOwed(w) && w.act === null)) && (c.always ? w.n > 0 || w.took : w.n >= c.wCallers);
        const busy = w.eff.some((id) => rules.arrival !== "carried" || !noPlace(w, stepOf(id)));
        const offers = offersDue(w);
        if (over(w) && !regOwed(w) && w.act === null && w.emits.length === 0 && w.hs.length === 0) {
          w.open = false;
          continue;
        }
        const holds = rules.end === "all" ? regOwed(w) || w.act !== null || offers.length > 0
          : rules.end === "registration" ? unsettled(w) : false;
        if (isDue && !busy && !holds && !(rules.caller === "hold" && w.hs.length > 0)) {
          if (w.act?.t === "reg") w.reg = -1;
          w.act = null;
          for (const h of w.hs) {
            const caller = s.callers.find((q) => q.x === h.x)!;
            if (rules.caller === "unconfirmed") {
              if (h.v !== "committed") bad ??= `4: ${h.x} is told "committed, not confirmed" and committed nothing`;
              caller.s = "again";
            }
            if (rules.caller === "carry") { if (!w.owed.some((o) => o.x === h.x)) w.owed.push(h); caller.s = "confirm"; }
            if (rules.caller === "owed") bad ??= tell(s, h.x, h.v === "committed" ? "owed" : h.v);
          }
          w.hs = []; w.here = []; w.told = []; w.settled = []; w.hereD = []; w.n = 0; w.took = false; delete w.gone; delete w.stands;
          if (rules.forgetsDeliveries) w.dl = [];
          for (const e of w.emits) if (e.st === 2) e.st = 0;
          // Whether the start is confirmed: as today, any later Run says so; or by what is still owed.
          w.sure ||= rules.startByKind || !w.emits.some((e) => e.r <= 1 && e.st !== 1);
          w.base = copy({ r: w.r, emits: w.emits, inputs: w.inputs, owed: w.owed, dl: w.dl });
          roll = true;
          continue;
        }
        if (rules.regFirst && w.act?.t === "off" && regOwed(w)) w.act = null;
        if (w.act === null && regOwed(w)) { w.act = { t: "reg", r: handOut(w), a: due(w), ans: null, dirty: false, ...w.nmOld ? { old: true } : {}, ...rules.sends ? { of: w.since } : {} }; continue; }
        if (w.act === null && offers.length > 0) {
          const { r } = offers[0]!;
          w.act = { t: "off", r, a: 0, ans: null, dirty: false };
          if (!w.told.includes(r)) w.told.push(r);
          continue;
        }
        break;
      }
    }
    // The ingress ends its Run between two actions only, and one that began with an item acts first.
    if (!i.rolling && !i.doing && (i.fresh || !i.due && i.n < c.iOthers)) {
      if (i.cur === null && i.q.length > 0) {
        const it = i.q.shift()!;
        i.cur = { it, ph: "read" };
        if (it.t === "d" && c.exact) i.cur = { it, ph: "do", todo: [{ id: it.id!, to: 0, a: c.dA, throws: false, start: false }], ans: null, went: [], all: [it.id!] };
      }
      i.doing = i.cur !== null;
    }
    return { ...bad === undefined ? {} : { bad }, ...roll ? { roll } : {} };
  };
  const go = (label: string, inner: boolean, change: (s: State) => string | undefined | void, iroll = false): void => {
    const s = copy(from);
    let bad = change(s) as string | undefined;
    const rested = rest(s);
    bad ??= rested.bad ?? broken(s);
    out.push({ to: s, label, inner, ...rested.roll ? { roll: true } : {}, ...iroll ? { iroll } : {}, ...bad === undefined ? {} : { bad } });
  };
  /** Rule 6: the addresses somebody was told of stand in the registry until W changes them. */
  const broken = (s: State): string | undefined => {
    for (const [k, w] of s.ws.entries()) {
      if (!w.open || over(w)) continue;
      const told = Math.max(0, ...s.callers.filter((q) => chainOf(q.x) === k && (q.v === "committed" || q.v === "owed")).map((q) => q.r));
      for (const [at, bit] of addresses.entries()) {
        if ((w.a & bit) === 0 || ((w.shard?.a ?? 0) & bit) !== 0) continue;
        if (told >= w.op[at]!) return `6: a caller was told of the wait at ${bit} opened by ${w.op[at]!}, the registry holds ${JSON.stringify(w.shard)}`;
        if (w.knows >= w.op[at]!) return `6: the ingress goes on after a delivery though ${nameOf(k)} waits at ${bit} since ${w.op[at]!}, the registry holds ${JSON.stringify(w.shard)}`;
      }
    }
    return undefined;
  };

  // The registry.
  const noKeysFor = (s: State, w: W, a: number): boolean => !s.keys && (w.shard === null || c.grows && a !== w.shard.a);
  const atShard = (s: State, k: number, r: number, a: number): Said => {
    const w = s.ws[k]!;
    if (w.shard !== null && w.shard.r > r) return rules.numbers ? "unheld" : "current";
    // On today's way a halted W withdraws under the very revision that was refused.
    if (rules.marks === "all" && w.mark !== undefined && (w.mark.r > r || w.mark.r === r && a !== 0)) return w.mark.r === r && w.mark.refused ? "refused" : "current";
    if (a === 0) { w.shard = null; if (rules.marks === "all") w.mark = { r, refused: false }; return "current"; }
    if (noKeysFor(s, w, a)) { if (rules.marks === "all") w.mark = { r, refused: true }; return "refused"; }
    w.shard = { r, a };
    return "current";
  };
  /** Under `sends`: what the shard does with the addresses `a` of the name `r`, and says of them. */
  const toShard = (s: State, k: number, r: number, a: number, old?: true): Said => {
    const w = s.ws[k]!;
    if (w.shard !== null && w.shard.r >= r) return w.shard.r === r ? "current" : "later";
    if (w.mark !== undefined && w.mark.r >= r) return w.mark.refused ? "refused" : w.mark.r === r ? "current" : "later";
    // A withdrawal needs no name kept: whatever it outranks was handed out before it and is as old.
    if (old && !rules.forgetsBlindly) { if (a === 0) { w.shard = null; delete w.mark; return "current"; } return "old"; }
    w.seen.push(`${r}/${a}`);
    if (a !== 0 && noKeysFor(s, w, a)) {
      if (rules.marks !== "none") w.mark = { r, refused: true };
      if (w.open && !over(w) && (rules.sends && rules.numbers ? w.nf <= r : nameNow(w) === r)) w.unheard = r;
      return "refused";
    }
    delete w.mark;
    w.shard = a === 0 ? null : { r, a };
    if (a === 0 && rules.marks === "all") w.mark = { r, refused: false };
    return "current";
  };
  /** Whether the shard has to ask W before it writes. */
  const asksFirst = (s: State, k: number, r: number, a: number): boolean => {
    const { last, shard } = s.ws[k]!;
    return rules.direct || rules.verify && a !== 0 && shard === null && !(last !== null && (last.r > r || last.r === r && (last.a === 0 || last.a === a)));
  };
  const register = (s: State, k: number, r: number, a: number): Said => {
    const w = s.ws[k]!;
    if (w.last !== null && w.last.r === r && w.last.a === a) return w.last.v;
    if (w.last !== null && (w.last.r > r || w.last.r === r && w.last.a === 0)) return rules.numbers ? "unheld" : "current";
    const v = atShard(s, k, r, a);
    w.last = { r, a, v };
    w.seen.push(`${r}/${a}`);
    return v;
  };
  // The ingress.
  /** Whether the next Run could carry the action under way, and the Updates its receivers need until it can. */
  const fits = (s: State): boolean => (s.i.cur?.todo?.length ?? 0) <= c.carries;
  const spare = (s: State): number => rules.shares && !fits(s) ? 2 * s.i.cur!.todo!.length : 0;
  const takes = (s: State): boolean => !s.i.rolling && s.i.n + spare(s) < (s.i.fresh ? 1 : c.iOthers);
  /** Whether the action under way waits for instance `k`, a settlement included. */
  const acting = (s: State, k: number): boolean => s.i.cur !== null && (s.i.cur.ph === "do" && c.exact ? s.i.cur.todo![0]!.to === k : s.i.cur.it.t === "e" ? s.i.cur.ph === "settle" && Math.floor(s.i.cur.it.r / 100) === k : s.i.cur.it.t === "d" && k === 0);
  const reached = (s: State, k: number): boolean => c.exact ? s.i.cur?.ph === "do" && s.i.cur.todo![0]!.to === k : k === 0 && s.i.cur?.it.t === "d";
  const known = (s: State, h: number): boolean => s.i.q.some((q) => q.t === "e" && q.r === h) || (s.i.cur?.it.t === "e" && s.i.cur.it.r === h) || s.i.led.includes(h);
  /** The offer of `h` arrives: its answer, `null` when it is refused, which writes nothing. */
  const offered = (s: State, h: number): Act["ans"] => {
    const { i } = s;
    if (i.n >= c.iServer || !(takes(s) || (rules.offer === "defer" && reached(s, Math.floor(h / 100))))) return null;
    if (known(s, h)) { if (!i.ids.includes(h)) { i.ids.push(h); i.n += 1; } return "accepted"; }
    if (rules.offer === "defer" && i.ids.includes(h) && i.wait.includes(h)) return "deferred";
    const noRoom = full(c, s) || i.wait.length > 0;
    if (noRoom && rules.offer === "refuse") return null;
    // It remembers one, the oldest, by an Update of its own; every further one, and that one again, is refused without a trace.
    if (noRoom && rules.offer === "fence" && i.noted !== 0) return null;
    if (!i.ids.includes(h)) { i.ids.push(h); i.n += 1; }
    if (!noRoom) { i.q.push({ t: "e", r: h }); if (i.noted === h) i.noted = 0; if (i.turned === h) delete i.turned; return "accepted"; }
    if (rules.offer === "fence") { i.noted = h; return "noted"; }
    if (!i.wait.includes(h)) i.wait.push(h);
    return "deferred";
  };
  const admit = (s: State): void => {
    while (s.i.wait.length > 0 && !full(c, s)) s.i.q.push({ t: "e", r: s.i.wait.shift()! });
  };
  /** What the Signals of `h` are when they are read: there, dealt with, or nowhere. */
  const signals = (s: State, h: number): "held" | "done" | "nowhere" => {
    const w = s.ws[Math.floor(h / 100)]!, r = h % 100;
    if (w.open) return w.emits.some((e) => e.r === r) ? "held" : "done";
    if (rules.closedRecord && s.rec.includes(h)) return "done";
    if (w.settled.includes(r)) return "done";
    if (w.base.emits.some((e) => e.r === r)) return "held";
    if (r <= w.base.r) return "done";
    return w.told.includes(r) ? "held" : "nowhere";
  };
  const acted = (s: State): void => { s.i.doing = false; s.i.fresh = false; };
  const done = (s: State): void => { s.i.cur = null; acted(s); admit(s); };

  // Deliveries, each an attempt of its own.
  const deliveriesOf = (k: number, id: string): Delivery[] => (c.receivers[k] ?? [])
    .map(({ to, a, throws, start }) => ({ id: `${id}>${nameOf(to)}`, to, a: a ?? null, throws: throws === true, start: start === true }));
  /** An answer of W to the ingress: with it goes the registration the registry has yet to acknowledge. */
  const handOver = (w: W): Due | null => {
    if (!unsettled(w)) return null;
    if (past) return w.nmOld ? [handOut(w), due(w), true] : [rules.direct ? w.since : handOut(w), due(w)];
    if (rules.landed) w.gone = w.r;
    const a = due(w), r = handOut(w);
    if (w.act?.t === "reg" && w.act.r === r && w.act.a === a) return [r, a];
    if (!rules.keepsAck) { w.reg = -1; if (w.act?.t === "reg") w.act.dirty = true; }
    return [r, a];
  };
  /** The delivery `d` arrives at its instance: the answer, `null` where the server refuses it or nothing can be told yet. */
  const arrives = (s: State, d: Delivery, stale: boolean): { ans: Answer | null; bad?: string } | null => {
    const w = s.ws[d.to]!;
    const own = <T extends { reg: Due | null; stale: boolean }>(first: T): Due | null => first.stale && !stale && !rules.anyReach ? null : first.reg;
    if (!w.open) {
      if (w.born === 0) return null;
      const first = w.hereD.find((h) => h.id === d.id), kept = w.base.dl.find(([id]) => id === d.id);
      if (first !== undefined) return { ans: { did: { r: first.r, thr: first.thr }, reg: null } };
      if (kept !== undefined) return { ans: { did: { r: kept[1], thr: kept[2] }, reg: null } };
      if (d.start && w.born === 2) return rules.startUnkept ? null : { ans: { did: { r: w.start![1], thr: w.start![2] }, reg: null } };
      return { ans: { did: null, reg: null } };
    }
    const first = w.hereD.find((h) => h.id === d.id);
    if (first !== undefined) return rules.answerWaits && unsettled(w) ? null : { ans: { did: { r: first.r, thr: first.thr }, reg: own(first) } };
    if (w.n >= c.wServer) return null;
    w.n += 1;
    if (rules.progress === "any") w.took = true;
    const before = d.start ? w.start ?? undefined : w.dl.find(([id]) => id === d.id);
    if (before === undefined && over(w)) return { ans: { did: null, reg: null } };
    let entry = before, bad: string | undefined;
    if (entry === undefined) {
      const behind = d.throws && rules.nested === "behind" && w.emits.length > 0;
      entry = [d.id, commit(w, { a: d.a, throws: behind }), d.throws && !behind];
      w.took = true;
      w.dl = [...w.dl, entry].slice(-c.dLedger);
      if (s.applied.includes(d.id)) bad = `2: ${nameOf(d.to)} takes the delivery ${d.id} twice`;
      s.applied.push(d.id);
    }
    const reg = rules.answerWaits ? null : handOver(w);
    w.hereD.push({ id: d.id, r: entry[1], thr: entry[2], reg, stale });
    return { ans: rules.answerWaits && unsettled(w) ? null : { did: { r: entry[1], thr: entry[2] }, reg }, ...bad === undefined ? {} : { bad } };
  };
  /** The ingress has done with the first of its deliveries. */
  const delivered = (s: State): string | undefined => {
    const cur = s.i.cur!, d = cur.todo!.shift()!, did = cur.ans!.did, w = s.ws[d.to]!;
    cur.ans = null;
    cur.went!.push(d.id);
    let bad: string | undefined;
    if (did === null && s.applied.includes(d.id)) bad = `2: the ingress is told that nobody took ${d.id}, which ${nameOf(d.to)} did`;
    if (did !== null) {
      w.knows = Math.max(w.knows, did.r);
      const older = did.thr ? w.emits.find((e) => e.r < did.r && !s.perf.includes(d.to * 100 + e.r)) : undefined;
      if (older !== undefined) bad ??= `1: the Signals of ${named(d.to * 100 + did.r)}, thrown by a delivery, are performed before those of ${older.r}`;
      if (did.thr) { const more = deliveriesOf(d.to, d.id).map((m) => ({ ...m, throws: false })); cur.todo!.push(...more); cur.all!.push(...more.map(({ id }) => id)); }
    }
    if (cur.todo!.length === 0) { if (cur.it.t === "e") { cur.ph = "settle"; acted(s); } else done(s); } else acted(s);
    return bad;
  };
  /** A verdict on a registration that an answer handed over. */
  const heardOver = (s: State, k: number, v: Said, r: number): string | undefined => {
    const w = s.ws[k]!;
    if (v !== "refused" || !w.open || over(w)) return undefined;
    // One that the latest hand-out has replaced, or that was decided meanwhile, says nothing.
    if (rules.landed && !(w.gone === r && (w.stands ?? -1) < r)) return undefined;
    if (rules.numbers && !rules.anyRefusal && (w.since !== r || w.reg === w.a)) return undefined;
    const held = w.a !== 0 && w.reg === w.a && w.shard?.a === w.a;
    halts(w);
    return held ? `5: ${nameOf(k)} halts for a refusal of ${r}, though the registry holds what it waits for and said so` : undefined;
  };
  /** Under `sends`: the shard's answer to what the ingress brought. Refused, it asks again until W, which hears it too, withdrew or is closed. */
  const answered = (s: State, k: number, r: number, v: Said): string | undefined => {
    const w = s.ws[k]!;
    if (v === "refused" && w.open && !rules.goesOn) return undefined;
    if (v !== "refused" && w.shard !== null && w.shard.r >= r && w.shard.r >= w.nf) w.held = w.since;
    if (c.exact) return delivered(s);
    done(s);
    return undefined;
  };
  const brings = (s: State, k: number, r: number, a: number, old?: true): string | undefined => {
    const w = s.ws[k]!;
    if (rules.anyHeld && w.shard !== null) return answered(s, k, r, "current");
    if (asksFirst(s, k, r, a)) { w.ask = { r, a, by: "delivery", yes: null }; return undefined; }
    const v = toShard(s, k, r, a, old);
    if (v !== "old" && (v !== "later" || rules.laterPasses)) return answered(s, k, r, v);
    // It asks W, by a Query, whether the shard acknowledged its present waits. If not, W's own way decides it and the ingress asks again.
    // After "later" as well: that one may be an entry of an earlier instance, which tells nothing of W's waits.
    return !w.open || !unsettled(w) || rules.changedWaits && r < w.own! ? answered(s, k, r, "current") : undefined;
  };
  /** Refused once, it hears the same until something changes. */
  const inVain = (k: number, r: number): boolean => { const { mark, open } = from.ws[k]!; return open && !rules.goesOn && mark?.refused === true && mark.r === r; };
  /** The verdict on the registration that the answer under way handed over: W hears a refusal, and the ingress goes on. */
  const collected = (s: State, k: number, v: Said, r: number): string | undefined => {
    if (c.notices && c.exact && v === "refused" && s.ws[k]!.open) { s.i.cur!.tell = r; return undefined; }
    return heardOver(s, k, v, r);
  };

  const { i } = from;
  // Callers.
  for (const caller of from.callers) {
    const step = stepOf(caller.x), x = caller.x, k = chainOf(x), w = from.ws[k]!;
    if (step.by === "start" && w.born === 0 && caller.s === "idle") {
      go(`${x} starts ${nameOf(k)}`, true, (s) => { Object.assign(s.ws[k]!, { born: 1, open: true }); s.callers.find((q) => q.x === x)!.s = "open"; });
      continue;
    }
    if (w.born === 1 && !w.open && caller.s === "again") go(`${x} ends uncertain`, true, (s) => { Object.assign(s.callers.find((q) => q.x === x)!, { s: "end", v: "uncertain" }); });
    if (w.born === 2 && (caller.s === "idle" || caller.s === "again" || caller.s === "confirm")) {
      const inner = true;
      // A start is known for good: whoever asks again sends its `settle` alone.
      const input = step.by === "start" ? [x, 1] as [string, number] : w.inputs.find(([q]) => q === x);
      const here = w.here.find(([q]) => q === x), owed = w.owed.find((q) => q.x === x);
      const say = (v: Verdict): void => go(`${x} hears "${v}"`, inner, (s) => tell(s, x, v));
      const unsure = (): void => go(`${x} ends uncertain`, inner, (s) => { Object.assign(s.callers.find((q) => q.x === x)!, { s: "end", v: "uncertain" }); });
      if (caller.known) {
        const pending = w.base.emits.some((e) => e.r <= caller.r && e.st !== 1);
        if (!w.open) say(caller.r <= w.base.r && !pending ? "committed" : "owed");
        else if (here !== undefined && here[1] !== null) say(here[1]);
        else if (here === undefined && w.n < c.wCallers) go(`${x} asks for its revision ${caller.r}`, inner, (s) => {
          const w2 = s.ws[k]!;
          w2.n += 1;
          if (rules.progress === "any") w2.took = true;
          s.callers.find((q) => q.x === x)!.s = "open";
          w2.hs.push({ x, v: "committed", r: caller.r });
          w2.here.push([x, null, caller.r]);
        });
      } else if (!w.open) {
        const kept = w.base.owed.find((q) => q.x === x), before = w.base.inputs.find(([q]) => q === x);
        const pending = (r: number): boolean => w.base.emits.some((e) => e.r <= r && e.st !== 1);
        if (step.by === "start") { if (w.sure) say("committed"); else if (rules.honest) say("owed"); else unsure(); }
        else if (kept !== undefined) { if (rules.honest) unsure(); else say(kept.v); }
        else if (before !== undefined) say(rules.honest && pending(before[1]) ? "owed" : "committed");
        else if (here !== undefined) { if (here[1] === null) unsure(); else say(here[1]); }
        else if (caller.s === "confirm") unsure();
        else say("rejected");
      } else if (here !== undefined) {
        if (here[1] !== null) say(here[1]);
        else go(`${x} joins its Update`, inner, (s) => { s.callers.find((q) => q.x === x)!.s = "open"; });
      } else if (input === undefined && owed === undefined && over(w)) {
        if (caller.s === "confirm") unsure(); else say("rejected");
      } else if (w.n < c.wCallers) {
        if (input === undefined && owed === undefined && caller.s === "confirm") unsure();
        else if (input === undefined && owed === undefined && caller.r === 0 && noPlace(w, step)) say("rejected");
        // Judged against the state it left itself, which it no longer fits.
        else if (input === undefined && owed === undefined && caller.r > 0) say("rejected");
        else go(`${x} ${caller.s === "idle" ? "arrives" : "is sent again"}`, inner, (s) => {
          const c2 = s.callers.find((q) => q.x === x)!, w2 = s.ws[k]!;
          w2.n += 1;
          const news = input === undefined && owed === undefined;
          if (news || rules.progress === "any") w2.took = true;
          let h: Handler = owed ?? { x, v: "committed", r: input?.[1] ?? 0 };
          if (news) {
            if (step.fails) h = { x, v: "failed", r: 0 };
            else {
              h = { x, v: "committed", r: commit(w2, step) };
              c2.r = h.r;
              w2.inputs = c.wLedger === 0 ? [] : [...w2.inputs, [x, h.r] as [string, number]].slice(-c.wLedger);
            }
          }
          c2.s = "open";
          w2.hs.push(h);
          w2.here.push([x, null, h.r]);
        });
      }
    }
    if (caller.s === "end" && caller.v !== null && from.losses > 0 && caller.v !== "uncertain") {
      go(`the answer to ${x} is lost`, false, (s) => { s.losses -= 1; const c2 = s.callers.find((q) => q.x === x)!; Object.assign(c2, { s: "again", v: null }); delete c2.known; });
    }
    if (c.commands && caller.s === "end" && caller.v === "committed" && caller.cmd === 0 && takes(from) && i.wait.length === 0 && i.noted === 0 && !full(c, from)) {
      go(`${x} sends its command`, true, (s) => { s.i.n += 1; s.i.q.push({ t: "c", x }); s.callers.find((q) => q.x === x)!.cmd = 1; });
    }
  }
  from.ws.forEach((w, k) => {
    const its = k === 0 ? "" : `${nameOf(k)}'s `;
    // The first Workflow Task of an instance somebody started.
    if (w.open && w.born === 1) {
      const caller = c.steps.find((q) => q.by === "start" && (q.k ?? 0) === k);
      if (caller !== undefined) go(`${nameOf(k)} runs its start`, true, (s) => {
        const w2 = s.ws[k]!, r = commit(w2, caller);
        Object.assign(w2, { born: 2, took: true, n: 1 });
        s.callers.find((q) => q.x === caller.id)!.r = r;
        w2.hs.push({ x: caller.id, v: "committed", r });
        w2.here.push([caller.id, null, r]);
      });
      else {
        const d = i.cur!.todo!.find((q) => q.start && q.to === k)!;
        const runs = (s: State): W => {
          const w2 = s.ws[k]!, r = commit(w2, { a: d.a });
          Object.assign(w2, { born: 2, took: true, start: [d.id, r, d.throws] });
          s.applied.push(d.id);
          return w2;
        };
        go(`${nameOf(k)} runs its start before the Update that asks for it`, true, (s) => { runs(s); });
        go(`${nameOf(k)} runs its start and answers`, true, (s) => {
          if (runs(s).startStale) arrives(s, d, true);
          const got = arrives(s, d, false)!;
          s.i.cur!.ans = got.ans;
        });
      }
    }
    // Its effects and Timers.
    const held = rules.awaits === "all" ? w.act !== null : rules.awaits === "registration" && w.act?.t === "reg";
    if (w.open && w.born === 2 && !over(w) && !held) {
      const stands = (id: string): boolean => rules.arrival !== "halts" && noPlace(w, stepOf(id));
      const applied = (s: State, id: string): string | undefined => {
        const w2 = s.ws[k]!;
        if (noPlace(w2, stepOf(id))) { halts(w2); return `8: ${nameOf(k)} halts at ${id}, whose Signals have no room beside those it still owes`; }
        commit(w2, stepOf(id));
        return undefined;
      };
      for (const id of w.eff) if (!stands(id)) go(`effect ${id} ends`, true, (s) => { const w2 = s.ws[k]!; w2.eff = w2.eff.filter((q) => q !== id); w2.took = true; return applied(s, id); });
      for (const id of from.left) if (chainOf(id) === k && !stands(id)) go(`Timer ${id} fires`, true, (s) => { s.left = s.left.filter((q) => q !== id); s.ws[k]!.took = true; return applied(s, id); });
    }
    // Its Activity.
    const act = w.act;
    if (w.open && act !== null) {
      const h = k * 100 + act.r;
      if (act.ans === null) {
        if (act.t === "reg" && rules.direct) {
          if (w.ask === null) go(`${nameOf(k)} has its shard read it`, true, (s) => {
            const w2 = s.ws[k]!;
            if (!rules.renews && s.i.gave.includes(`${k}/${act.r}/${act.a}`)) { w2.act!.ans = "undecided"; return; }
            w2.ask = { r: act.r, a: act.a, by: "W", yes: null };
          });
        } else if (act.t === "reg" && rules.sends) {
          if (w.ask === null) go(`${nameOf(k)}'s waits ${act.a} of ${act.r} reach its shard`, true, (s) => {
            if (asksFirst(s, k, act.r, act.a)) { s.ws[k]!.ask = { r: act.r, a: act.a, by: "W", yes: null }; return; }
            s.ws[k]!.act!.ans = toShard(s, k, act.r, act.a, act.old);
          });
        } else if (act.t === "reg") {
          if (w.ask === null && i.n < c.iServer && (rules.regPasses || takes(from) || reached(from, k) && !rules.answerWaits || rules.target && acting(from, k))) go(`${its}registration ${act.a} of ${act.r} arrives`.replace(/^r/, "the r"), true, (s) => {
            if (!rules.renews && s.i.gave.includes(`${k}/${act.r}/${act.a}`)) { s.ws[k]!.act!.ans = "undecided"; return; }
            s.i.n += 1;
            if (asksFirst(s, k, act.r, act.a)) { s.ws[k]!.ask = { r: act.r, a: act.a, by: "W", yes: null }; return; }
            const v = register(s, k, act.r, act.a);
            s.ws[k]!.act!.ans = v;
            if (v === "refused") s.ws[k]!.unheard = act.r;
          });
        } else {
          const probe = copy(from), ans = offered(probe, h);
          if (ans !== null) go(`the offer of ${named(h)} arrives: ${ans}`, true, (s) => {
            s.ws[k]!.act!.ans = offered(s, h);
            if (ans === "noted" && rules.keepsPlace) s.i.turned = h;
          });
          else if (rules.keepsPlace && i.turned === undefined && i.noted === 0 && takes(from) && full(c, from)) go(`the offer of ${named(h)} is refused for want of room`, true, (s) => { s.i.turned = h; });
        }
      } else {
        go(`${nameOf(k)} hears "${act.ans}" of ${act.r}`, true, (s) => {
          const v = s.ws[k]!, heard = v.act!;
          v.act = null;
          if (heard.ans === "undecided") return undefined;
          if (heard.t === "reg" && rules.firstVerdict && v.unheard === heard.r && heard.ans === "current") return `5: the registration of ${heard.r} was refused, that answer was lost, and ${nameOf(k)} hears "current"`;
          if (heard.t === "reg" && rules.numbers) {
            // An answer for another registration than the present one says nothing, and "unheld" lets W make it again.
            // Under `sends` W judges by its own count, never by the name, which a replay may compute anew.
            const present = !rules.sends ? heard.r === nameNow(v) : heard.of === v.since;
            if (present && heard.ans === "refused" && !over(v)) {
              if (past && (v.held ?? 0) >= (heard.of ?? heard.r)) return `5: ${nameOf(k)} halts for a refusal of ${heard.r}, which the ingress was told is held`;
              halts(v);
            }
            else if (present && (heard.ans === "current" || heard.ans === "later" && rules.laterHolds)) v.reg = heard.a;
            else if (present && heard.ans === "old") rises(v);
            else if (present && heard.ans === "later") { v.nm = Math.max(v.nm, v.shard?.r ?? 0, v.mark?.r ?? 0); rises(v); }
            if (v.unheard === heard.r || heard.ans === "current" && v.unheard < heard.r) v.unheard = 0;
          } else if (heard.t === "reg") {
            if (rules.landed && heard.ans === "current") v.stands = Math.max(v.stands ?? -1, heard.r);
            if (rules.landed && heard.ans === "refused" && heard.dirty) return undefined;
            if (heard.ans === "refused") { if (!over(v)) { v.halt = true; v.eff = []; if (rules.withdraws) v.reg = -1; } }
            else if (!heard.dirty) v.reg = heard.a;
            if (v.unheard === heard.r || heard.ans === "current" && v.unheard < heard.r) v.unheard = 0;
          } else {
            const e = v.emits.find((q) => q.r === heard.r);
            if (e !== undefined) e.st = heard.ans === "accepted" ? 1 : 2;
          }
          return undefined;
        });
      }
      if (from.drops > 0 && act.ans !== null) go(`the answer "${act.ans}" of ${named(h)} is lost and the attempt repeated`, false, (s) => { s.drops -= 1; s.ws[k]!.act!.ans = null; });
      if (from.lates > 0 && (act.t === "off" || act.a !== 0)) {
        if (act.t === "off" || !past) go(`a copy of the ${act.t === "reg" ? "registration" : "offer"} of ${named(h)} is delayed`, false, (s) => { s.lates -= 1; s.late.push({ at: "ingress", t: act.t, k, r: act.r, a: act.a }); });
        if (act.t === "reg" && (act.ans !== null || rules.sends)) go(`a copy of the shard's write of ${named(h)} is delayed`, false, (s) => { s.lates -= 1; s.late.push({ at: "shard", t: "reg", k, r: act.r, a: act.a, ...act.old ? { old: true } : {} }); });
      }
    }
    if (w.ask !== null) {
      const { r, a, by, yes } = w.ask;
      if (from.timeouts > 0) go(`the shard's question about ${named(k * 100 + r)} runs out`, false, (s) => {
        const w2 = s.ws[k]!;
        s.timeouts -= 1;
        w2.ask = null;
        if (rules.lateWrites) s.late.push({ at: "shard", t: "reg", k, r, a, blind: true });
        // Under the name it was asked by, whatever the shard read meanwhile.
        const asked = by === "W" && w2.act !== null ? [w2.act.r, w2.act.a] : by === "delivery" ? s.i.cur!.ans!.reg! : [r, a];
        if (by !== "late" && !rules.renews) s.i.gave.push(`${k}/${asked.join("/")}`);
        if (by === "W" && !rules.renews && w2.act?.t === "reg" && (rules.direct || w2.act.r === r)) w2.act.ans = "undecided";
        if (by === "delivery" && !c.exact) throw new Error("a question that runs out needs exact deliveries");
      });
      if (rules.direct) {
        if (yes === null) go(`the shard reads ${nameOf(k)}`, true, (s) => { const w2 = s.ws[k]!; Object.assign(w2.ask!, { r: w2.since, a: w2.open ? due(w2) : 0, yes: true }); });
        else go(`the shard writes what it read of ${nameOf(k)} as of ${r}`, true, (s) => {
          const w2 = s.ws[k]!, v: Said = a !== 0 && (noKeysFor(s, w2, a) || w2.mark?.r === r) ? "refused" : "current";
          w2.ask = null;
          if (rules.marks !== "none") { if (v === "refused") w2.mark = { r, refused: true }; else delete w2.mark; }
          if (v === "current") w2.shard = a === 0 ? null : { r, a };
          if (by === "W" && w2.act?.t === "reg") Object.assign(w2.act, { r, a, ans: v });
          if (by === "W" && s.i.cur?.joined && s.i.cur.todo![0]!.to === k) {
            delete s.i.cur.joined;
            if (v === "current" && (rules.anyHeld || r >= s.i.cur.ans!.reg![0])) { if (a !== 0) w2.held = r; return delivered(s); }
          }
          if (by === "delivery" && v === "current" && a !== 0) w2.held = r;
          // W hears its refusal itself; the ingress asks until there is none.
          if (by !== "delivery") return undefined;
          if (v === "refused" && !rules.goesOn) return undefined;
          if (c.exact) return delivered(s);
          done(s);
          return undefined;
        });
      } else if (yes === null) go(`the shard asks ${nameOf(k)} whether it still waits as of ${r}`, true, (s) => { const w2 = s.ws[k]!; w2.ask!.yes = w2.open && due(w2) === a && (!rules.numbers || rules.asksContent || nameNow(w2) === r); });
      else go(`the shard decides ${named(k * 100 + r)}: ${yes ? "written if there is room" : "passed over"}`, true, (s) => {
        const w2 = s.ws[k]!;
        w2.ask = null;
        if (rules.sends) {
          const v = yes ? toShard(s, k, r, a) : "unheld";
          if (by === "W" && w2.act?.t === "reg" && w2.act.r === r) w2.act.ans = v;
          return by === "delivery" ? answered(s, k, r, v) : undefined;
        }
        let v: Said = rules.numbers ? "unheld" : "current";
        if (by === "late") { if (yes) atShard(s, k, r, a); return undefined; }
        if (yes) v = register(s, k, r, a); else w2.last = { r, a, v };
        if (by === "W") {
          if (w2.act?.t === "reg" && w2.act.r === r) w2.act.ans = v;
          if (v === "refused") w2.unheard = r;
          return undefined;
        }
        const bad = collected(s, k, v, r);
        if (c.exact) return s.i.cur!.tell !== undefined ? bad : bad ?? delivered(s);
        done(s);
        return bad;
      });
    }
  });
  // Late copies: nobody hears their answer.
  from.late.forEach((l, at) => l.t === "ref" ? (from.ws[l.k]!.open && from.ws[l.k]!.n >= c.wServer ? undefined : go(`the late refusal of ${named(l.k * 100 + l.r)} reaches ${nameOf(l.k)}`, true, (s) => {
      s.late.splice(at, 1);
      if (s.ws[l.k]!.open) Object.assign(s.ws[l.k]!, { n: s.ws[l.k]!.n + 1, took: s.ws[l.k]!.took || rules.progress === "any" });
      return heardOver(s, l.k, "refused", l.r);
    })) : from.ws[l.k]!.ask !== null && l.t === "reg" ? undefined
    : l.t === "del" ? go(`the late delivery ${l.d.id} reaches ${nameOf(l.k)}`, true, (s) => { s.late.splice(at, 1); return arrives(s, l.d, l.stale)?.bad; })
    : go(`the late ${l.t === "reg" ? "registration" : "offer"} of ${named(l.k * 100 + l.r)} reaches the ${l.at}`, true, (s) => {
      s.late.splice(at, 1);
      const w = s.ws[l.k]!;
      // The shard knows nothing of what the ingress remembers.
      const asks = l.t === "reg" && (rules.direct || (l.at === "shard" ? rules.verify && w.shard === null : asksFirst(s, l.k, l.r, l.a)));
      if (l.at === "shard") {
        if (rules.sends) {
          if (rules.marks !== "all" && w.seen.includes(`${l.r}/${l.a}`)) return;
          if (asksFirst(s, l.k, l.r, l.a)) w.ask = { r: l.r, a: l.a, by: "late", yes: null }; else toShard(s, l.k, l.r, l.a, l.old);
          return;
        }
        if (l.blind) { atShard(s, l.k, l.r, l.a); return; }
        if (w.seen.includes(`${l.r}/${l.a}`)) return;
        if (asks) w.ask = { r: l.r, a: l.a, by: "late", yes: null }; else atShard(s, l.k, l.r, l.a);
        return;
      }
      if (!takes(s)) return;
      if (l.t === "off") { offered(s, l.k * 100 + l.r); return; }
      s.i.n += 1;
      if (asks) w.ask = { r: l.r, a: l.a, by: "late", yes: null }; else register(s, l.k, l.r, l.a);
    }));
  // The ingress.
  const ends = (s: State): void => {
    Object.assign(s.i, { n: 0, ids: [], rolling: false, due: false, wait: [], fresh: s.i.cur !== null });
    if (!rules.direct) s.i.gave = [];
    for (const w of s.ws) w.last = null;
    if (rules.losesPlace && s.i.cur?.ph === "do" && s.i.cur.went!.length > 0) { s.i.cur.ph = "settle"; s.i.cur.todo = []; }
  };
  // The ingress waits for the registration it was handed.
  const waits = !rules.direct && from.ws.some((w) => w.ask !== null);
  if (i.rolling) {
    const k = Math.floor(i.wait[0]! / 100), w = from.ws[k]!;
    if (!w.open || w.n < c.wServer) go("the ingress hands its waiting offers back and ends its Run", true, (s) => {
      const w2 = s.ws[k]!, his = s.i.wait.filter((h) => Math.floor(h / 100) === k);
      if (w2.open) {
        w2.n += 1; w2.took = true;
        for (const e of w2.emits) if (e.st === 2 && his.includes(k * 100 + e.r)) e.st = 0;
        if (w2.act?.ans === "deferred") w2.act.ans = null;
      }
      s.i.wait = s.i.wait.filter((h) => !his.includes(h));
      if (s.i.wait.length === 0) ends(s);
    }, true);
  } else if (!waits && !i.doing && fits(from) && (i.due || i.n >= c.iOthers) && !i.fresh) {
    go(i.wait.length > 0 ? "the ingress begins to end its Run" : "the ingress continues as new", true, (s) => {
      if (s.i.wait.length > 0) s.i.rolling = true; else ends(s);
    }, i.wait.length === 0);
  }
  const target = i.cur === null ? null : i.cur.it.t === "e" && i.cur.ph === "settle" ? Math.floor(i.cur.it.r / 100) : i.cur.it.t === "d" ? 0 : null;
  const noRoom = target !== null && from.ws[target]!.open && from.ws[target]!.n >= c.wServer;
  const blocked = i.doing && noRoom && (i.cur!.it.t === "d" && !over(from.ws[0]!) || i.cur!.it.t === "e" && rules.settle === "update");
  // It sees only that no answer came, not why, so it leaves an attempt that is taken meanwhile as well.
  const unanswered = c.exact && i.doing && i.cur?.ph === "do";
  /** The fan-out it is about to begin needs more than this Run has left: the next one begins it. */
  const wide = rules.shares && i.doing && !i.fresh && i.cur?.it.t === "e" && i.cur.ph === "read" && c.exact ? (c.receivers[Math.floor(i.cur.it.r / 100)] ?? []).length : 0;
  const tooWide = wide > c.carries && i.n + 2 * wide > c.iOthers;
  if (tooWide && !waits) go("the ingress continues as new before its fan-out", true, (s) => { s.i.doing = false; ends(s); }, true);
  if (rules.leaves && (unanswered || blocked) && !waits && fits(from) && i.n >= c.iOthers) go("the ingress continues as new, its action still to be done", true, (s) => {
    s.i.doing = false;
    if (s.i.cur!.ph === "do") {
      if (s.i.cur!.tell !== undefined) s.late.push({ at: "W", t: "ref", k: s.i.cur!.todo![0]!.to, r: s.i.cur!.tell, a: 0 });
      delete s.i.cur!.tell;
      s.i.cur!.ans = null;
      if (!rules.keepsReach) {
        for (const w of s.ws) if (w.born === 1) w.startStale = true;
        for (const w of s.ws) for (const h of w.hereD) h.stale = true;
        for (const l of s.late) if (l.t === "del") l.stale = true;
      }
    }
    ends(s);
  }, true);
  if (from.iRolls > 0 && i.n > 0 && !i.due && !i.rolling) go("the ingress's Run is due to end", false, (s) => { s.iRolls -= 1; s.i.due = true; });
  // An open W offers it again, unless what is remembered came of a late copy: then nobody does.
  if (i.noted !== 0 && (rules.takesUp || !from.ws[Math.floor(i.noted / 100)]!.open) && !full(c, from)) go(`the ingress takes up ${named(i.noted)}`, true, (s) => { s.i.q.push({ t: "e", r: s.i.noted }); if (s.i.turned === s.i.noted) delete s.i.turned; s.i.noted = 0; });
  if (i.doing && i.cur !== null) {
    const { it, ph } = i.cur;
    if (it.t === "e" && ph === "read" && tooWide) {
      // It ends its Run first.
    } else if (i.cur.tell !== undefined) {
      const g = i.cur.tell, { to } = i.cur.todo![0]!, w = from.ws[to]!;
      if (!w.open || w.n < c.wServer) go(`the ingress tells ${nameOf(to)} that ${g} was refused`, true, (s) => {
        delete s.i.cur!.tell;
        if (s.ws[to]!.open) Object.assign(s.ws[to]!, { n: s.ws[to]!.n + 1, took: s.ws[to]!.took || rules.progress === "any" });
        return heardOver(s, to, "refused", g) ?? delivered(s);
      });
    } else if (it.t === "e" && ph === "read") {
      const h = it.r, k = Math.floor(h / 100);
      go(`the ingress performs ${named(h)}`, true, (s) => {
        const found = signals(s, h);
        const todo = c.exact && found === "held" ? deliveriesOf(k, named(h)) : [];
        s.i.cur = todo.length > 0 ? { it, ph: "do", todo, ans: null, went: [], all: todo.map(({ id }) => id) } : { it, ph: "settle" };
        acted(s);
        if (found === "nowhere") return `2: the accepted Signals of ${named(h)} are lost`;
        if (found === "done") return s.perf.includes(h) ? undefined : `2: the accepted Signals of ${named(h)} are passed over`;
        const his = s.perf.filter((q) => Math.floor(q / 100) === k), again = his.includes(h), later = his.some((q) => q > h);
        s.perf.push(h);
        if (again) return `2: the Signals of ${named(h)} are performed twice`;
        if (later) return `1: the Signals of ${named(h)} are performed after ${named(Math.max(...his))}`;
        return undefined;
      });
    } else if (ph === "do") {
      const d = i.cur.todo![0]!, w = from.ws[d.to]!;
      if (i.cur.ans === null) {
        if (d.start && w.born === 0) go(`the start of ${nameOf(d.to)} is created`, true, (s) => { Object.assign(s.ws[d.to]!, { born: 1, open: true }); });
        else if (w.born === 2 || !w.open) {
          if (arrives(copy(from), d, false) !== null) go(`the delivery ${d.id} is answered`, true, (s) => {
            const got = arrives(s, d, false)!;
            s.i.cur!.ans = got.ans;
            return got.bad;
          });
        }
        if (from.lates > 0 && w.born === 2) go(`a copy of the delivery ${d.id} is delayed`, false, (s) => { s.lates -= 1; s.late.push({ at: "W", t: "del", k: d.to, r: 0, a: 0, d, stale: false }); });
      } else {
        const handed = i.cur.ans?.reg ?? null;
        // The question about it ran out in this Run, and asked again under its first name it is told so again.
        const mute = handed !== null && !rules.renews && i.gave.includes(`${d.to}/${handed.join("/")}`);
        if (rules.sends && handed !== null) {
          if (w.ask === null && !inVain(d.to, handed[0])) go(`the ingress brings ${named(d.to * 100 + handed[0])} to the shard`, true, (s) => brings(s, d.to, ...handed));
          if (from.lates > 0 && handed[1] !== 0) go(`a copy of the ingress's write of ${named(d.to * 100 + handed[0])} is delayed`, false, (s) => { s.lates -= 1; s.late.push({ at: "shard", t: "reg", k: d.to, r: handed[0], a: handed[1], ...handed[2] ? { old: true } : {} }); });
        } else if (rules.direct && handed !== null && w.ask?.by === "W" && i.cur.joined === undefined) go(`the ingress joins the reading of ${nameOf(d.to)}`, true, (s) => { s.i.cur!.joined = true; });
        else if (w.ask === null && !mute) go(`the ingress hears of ${d.id}`, true, (s) => {
          const reg = s.i.cur!.ans!.reg, w2 = s.ws[d.to]!;
          if (reg !== null) {
            if (asksFirst(s, d.to, reg[0], reg[1])) { w2.ask = { r: reg[0], a: reg[1], by: "delivery", yes: null }; return undefined; }
            const v = register(s, d.to, reg[0], reg[1]), bad = collected(s, d.to, v, reg[0]);
            if (bad !== undefined || s.i.cur!.tell !== undefined) return bad;
          }
          return delivered(s);
        });
        // One it heard, whose registration it is making, is lost no more.
        if (from.drops > 0 && w.ask?.by !== "delivery" && i.cur.joined === undefined) go(`the answer to ${d.id} is lost and the attempt repeated`, false, (s) => { s.drops -= 1; s.i.cur!.ans = null; });
        if (from.lates > 0) go(`a copy of the delivery ${d.id} is delayed`, false, (s) => { s.lates -= 1; s.late.push({ at: "W", t: "del", k: d.to, r: 0, a: 0, d, stale: false }); });
      }
    } else if (it.t === "e") {
      const h = it.r, k = Math.floor(h / 100), w = from.ws[k]!;
      if (!w.open || rules.settle === "signal" || w.n < c.wServer) go(`the ingress settles ${named(h)}`, true, (s) => {
        const w2 = s.ws[k]!, missed = s.i.cur!.all?.filter((id) => !s.i.cur!.went!.includes(id)) ?? [];
        if (w2.open) {
          if (rules.settle === "update") w2.n += 1;
          w2.took = w2.took || rules.progress === "any" || w2.emits.some((e) => e.r === h % 100);
          w2.emits = w2.emits.filter((e) => e.r !== h % 100);
          w2.settled.push(h % 100);
        } else if (rules.closedRecord) s.rec.push(h);
        if (!s.i.led.includes(h)) s.i.led.push(h);
        done(s);
        return missed.length === 0 ? undefined : `2: the delivery ${missed[0]!} is never made`;
      });
    } else if (it.t === "c") {
      go(`the command of ${it.x} is performed`, true, (s) => {
        const caller = s.callers.find((q) => q.x === it.x)!;
        caller.cmd = 2;
        done(s);
        if (stepOf(it.x).throws && !s.perf.includes(chainOf(it.x) * 100 + caller.r)) return `3: the command of ${it.x} is performed before the Signals of ${caller.r}, of which it was told`;
        return undefined;
      });
    } else if (it.t === "p") {
      go("another command is performed", true, (s) => { done(s); });
    } else {
      const w = from.ws[0]!;
      // Refused, it asks again; between two of its requests the shard takes W's own.
      if (ph === "settle" && rules.sends) {
        const [r, a, old] = i.cur.reg!;
        if (w.ask === null && !inVain(0, r)) go(`the ingress brings ${r} to the shard`, true, (s) => brings(s, 0, r, a, old));
      } else if (ph === "settle") { if (rules.direct && w.ask === null) go("the ingress has the shard read W again", true, (s) => { s.ws[0]!.ask = { r: 0, a: 0, by: "delivery", yes: null }; }); }
      else if (w.ask === null && (!w.open || over(w) || w.n < c.wServer)) go("the delivery reaches W", true, (s) => {
        const w2 = s.ws[0]!;
        if (w2.open && !over(w2)) {
          w2.n += 1; w2.took = true;
          commit(w2, { a: c.dA });
          if (rules.sends && unsettled(w2)) { Object.assign(s.i.cur!, { ph: "settle", reg: handOver(w2)! }); return undefined; }
          if (unsettled(w2)) {
            const r = handOut(w2);
            w2.reg = -1;
            if (w2.act?.t === "reg") w2.act.dirty = true;
            if (asksFirst(s, 0, r, due(w2))) { w2.ask = { r, a: due(w2), by: "delivery", yes: null }; s.i.cur!.ph = "settle"; return undefined; }
            const bad = heardOver(s, 0, register(s, 0, r, due(w2)), r);
            if (bad !== undefined) return bad;
          }
        }
        done(s);
        return undefined;
      });
    }
  }
  // A stranger's registration, which leaves the receivers ahead what they need.
  if (from.strangers > 0 && !i.rolling && i.n < c.iServer && (past || rules.regPasses || takes(from))) go("the registration of a stranger arrives", true, (s) => { s.strangers -= 1; if (!past) s.i.n += 1; });
  if (takes(from) && i.wait.length === 0 && i.noted === 0 && !full(c, from)) {
    if (from.plain > 0) go("another command is accepted", false, (s) => {
      s.plain -= 1; s.i.n += 1; s.i.q.push({ t: "p" });
      return s.i.turned === undefined ? undefined : `9: a new command is taken before the Signals of ${named(s.i.turned)}, which were there first`;
    });
    if (from.deliveries > 0) go("a command for W is accepted", false, (s) => { s.i.n += 1; s.i.q.push(c.exact ? { t: "d", id: `d${s.deliveries}` } : { t: "d" }); s.deliveries -= 1; });
  }
  // What else may happen.
  if (from.terms > 0) from.ws.forEach((w, k) => {
    if (w.open && c.mortal.includes(k)) go(`${nameOf(k)} is terminated`, false, (s) => {
      s.terms -= 1;
      const w2 = s.ws[k]!;
      Object.assign(w2, { open: false, act: null, eff: [], hs: [], killed: true });
      for (const caller of s.callers) if (caller.s === "open" && chainOf(caller.x) === k) caller.s = rules.caller === "carry" && w2.owed.some((o) => o.x === caller.x) ? "confirm" : "again";
    });
  });
  if (from.evicts > 0 && i.led.length > 0) go("the ingress's ledger yields its oldest", false, (s) => { s.evicts -= 1; s.i.led.shift(); });
  if (from.sRolls > 0 && from.ws.every((w) => w.ask === null) && from.ws.some((w) => w.seen.length > 0)) go("the shard continues as new", false, (s) => { s.sRolls -= 1; for (const w of s.ws) w.seen = []; if (rules.direct) s.i.gave = []; });
  // The shard drops the oldest names to keep its room. What was handed out no later than a dropped one is old from then on: of
  // the same instance that is every name up to it, and where others filled the room, whatever is under way.
  if (from.forgets > 0 && rules.sends) {
    const age = (s: State, k: number | null, to: number): void => {
      for (const [n, w] of s.ws.entries()) if (k === null || n === k) {
        delete w.mark;
        if (w.nm <= to) w.nmOld = true;
        if (w.act?.t === "reg" && w.act.r <= to) w.act.old = true;
        for (const h of w.hereD) if (h.reg !== null && h.reg[0] <= to) h.reg[2] = true;
      }
      for (const l of s.late) if (l.at === "shard" && l.t === "reg" && (k === null || l.k === k) && l.r <= to) l.old = true;
      const { cur } = s.i, target = cur?.ph === "do" && c.exact ? cur.todo![0]!.to : 0;
      for (const reg of [cur?.reg, cur?.ans?.reg]) if (reg !== undefined && reg !== null && (k === null || target === k) && reg[0] <= to) reg[2] = true;
    };
    from.ws.forEach((w, k) => { if (w.mark !== undefined) go(`the shard forgets the name ${named(k * 100 + w.mark.r)}`, false, (s) => { s.forgets -= 1; age(s, k, w.mark!.r); }); });
    go("the shard forgets all names", false, (s) => { s.forgets -= 1; age(s, null, Infinity); });
  }
  if (from.behind > 0 && rules.sends) from.ws.forEach((w, k) => {
    if (w.act?.t === "reg" && w.act.ans === null && w.act.old === undefined && w.act.a !== 0 && w.act.r === w.nm) go(`${nameOf(k)}'s clock is behind, and ${w.act.r} is old at once`, false, (s) => {
      s.behind -= 1;
      s.ws[k]!.act!.old = true;
      s.ws[k]!.nmOld = true;
      const { cur } = s.i, target = cur?.ph === "do" && c.exact ? cur.todo![0]!.to : 0;
      for (const reg of [cur?.reg, cur?.ans?.reg]) if (reg !== undefined && reg !== null && target === k && reg[0] <= w.nm) reg[2] = true;
      for (const h of s.ws[k]!.hereD) if (h.reg !== null && h.reg[0] <= w.nm) h.reg[2] = true;
    });
  });
  // TD-002: the live Run took the clock of the task before, a replay takes the later one.
  if (from.replays > 0 && rules.sends) from.ws.forEach((w, k) => {
    if (w.open && w.nm > 0) go(`${nameOf(k)} is replayed and names its waits ${w.nm + 1}`, false, (s) => { s.replays -= 1; rises(s.ws[k]!); if (rules.changedWaits) s.ws[k]!.own = s.ws[k]!.nm; });
  });
  if (!from.keys) go("the registry gets room", false, (s) => { s.keys = true; });
  return out;
}

/** Whether nothing is left to do, and what is wrong with such a state. */
const finished = (s: State): boolean => s.i.cur === null && s.i.q.length === 0 && s.i.wait.length === 0 && s.i.noted === 0 && s.late.length === 0 && s.strangers === 0 &&
  s.callers.every((k) => k.s === "end" && (k.v !== "committed" || k.cmd !== 1)) &&
  s.ws.every((w) => w.ask === null && !(w.open && w.born === 1) && (!w.open || w.emits.length === 0 && w.act === null && !regOwed(w)));
function wrongAtRest(s: State): string | undefined {
  for (const [k, w] of s.ws.entries()) {
    const it = k === 0 ? "W" : nameOf(k);
    if (w.unheard !== 0 && !w.halt && w.open) return `5: the registration of ${w.unheard} was refused and ${it} goes on`;
    if (w.shard !== null && w.shard.left === undefined && (w.open ? due(w) === 0 : !w.killed)) return `6: the registry keeps ${JSON.stringify(w.shard)} of an instance that ${w.open ? "waits for nothing" : "ended"}`;
    if (w.open && !over(w) && w.a !== 0 && w.shard?.a !== w.a) return `6: the registry lacks what ${it} waits for`;
  }
  return undefined;
}

/** `s` without what no later step reads: without late copies nobody asks for a settled hand-off or a decided registration again, and only a closed W is read from its records. */
function slim(c: Case, s: State): State {
  const { ws, i } = s, copies = s.lates > 0 || s.late.length > 0;
  if (!copies) {
    for (const w of ws) w.seen = [];
    i.led = i.led.filter((h) => ws[Math.floor(h / 100)]!.emits.some((e) => e.r === h % 100));
    const live = new Set(i.cur?.todo?.map(({ id }) => id));
    for (const w of ws) {
      w.dl = w.dl.filter(([id]) => live.has(id) || w.start?.[0] === id);
      w.base.dl = w.base.dl.filter(([id]) => live.has(id));
      w.hereD = w.hereD.filter(({ id }) => live.has(id));
    }
    s.applied = s.applied.filter((id) => live.has(id));
  }
  if (s.terms === 0 && !c.noKeys && !c.steps.some((k) => k.ends)) for (const w of ws) if (w.open) {
    w.told = []; w.settled = []; w.base = { r: 0, emits: [], inputs: [], owed: [], dl: [] };
  }
  for (const w of ws) if (w.held !== undefined && w.held !== w.since) delete w.held;
  // Whoever has its answer for good reads W no more.
  if (s.losses === 0) {
    const answered = (x: string): boolean => s.callers.find((k) => k.x === x)!.s === "end";
    for (const w of ws) {
      w.here = w.here.filter(([k]) => !answered(k));
      if (c.wLedger >= c.steps.length) w.inputs = w.inputs.filter(([k]) => !answered(k));
    }
  }
  if (!c.steps.some((k) => k.by === "start")) for (const w of ws) w.sure = false;
  return s;
}

interface Found { rule: string; path: string[] }
interface Result {
  states: number; complete: boolean; found: Map<string, Found>;
  /** Every schedule of at most so many steps was searched. */
  depth: number;
}
/** Where a search stops for want of room, well below what a hosted runner has: resident memory and the files of the queue. */
const roomBytes = { memory: 8 * 2 ** 30, files: 8 * 2 ** 30 };


/** Numbers without end, outside the heap. */
class Ints {
  private data = new Int32Array(1 << 16);
  length = 0;
  push(value: number): void {
    if (this.length === this.data.length) { const more = new Int32Array(this.data.length * 2); more.set(this.data); this.data = more; }
    this.data[this.length] = value;
    this.length += 1;
  }
  at(index: number): number { return this.data[index]!; }
}
/** The states still to be expanded, in order: full blocks wait in files, so that neither heap nor memory holds them. */
class Queue {
  static readonly block = 1 << 24;
  private readonly folder = mkdtempSync(join(tmpdir(), "protocol-model-"));
  private tail: Buffer = Buffer.alloc(Queue.block); private tailAt = 0;
  private head: Buffer | null = null; private headAt = 0; private headEnd = 0;
  private readonly files: string[] = [];
  private written = 0;
  /** The bytes ever written to files, read ones included. */
  spilled = 0;
  push(text: string): void {
    const bytes = Buffer.byteLength(text, "latin1");
    if (this.tailAt + bytes + 4 > Queue.block) {
      const file = join(this.folder, String(this.written)), handle = openSync(file, "w"), packed = deflateRawSync(this.tail.subarray(0, this.tailAt), { level: 1 });
      this.written += 1;
      this.spilled += packed.length;
      writeSync(handle, packed);
      closeSync(handle);
      this.files.push(file);
      this.tailAt = 0;
    }
    this.tailAt = this.tail.writeInt32LE(bytes, this.tailAt);
    this.tailAt += this.tail.write(text, this.tailAt, "latin1");
  }
  shift(): string {
    if (this.head === null || this.headAt === this.headEnd) {
      const file = this.files.shift();
      if (file === undefined) { this.head = Buffer.from(this.tail.subarray(0, this.tailAt)); this.tailAt = 0; } else { this.head = inflateRawSync(readFileSync(file)); rmSync(file); }
      this.headAt = 0;
      this.headEnd = this.head.length;
    }
    const bytes = this.head.readInt32LE(this.headAt), from = this.headAt + 4;
    this.headAt = from + bytes;
    return this.head.toString("latin1", from, this.headAt);
  }
  close(): void { rmSync(this.folder, { recursive: true }); }
}
/** The number of each state, by the first 128 bits of its SHA-256. Two states with one digest would hide one of them. */
class Known {
  private table = new Int32Array(1 << 17).fill(-1);
  private readonly digests = new Ints();
  count = 0;
  is(id: number, text: string): boolean {
    const digest = createHash("sha256").update(text, "latin1").digest();
    return [0, 1, 2, 3].every((part) => this.digests.at(id * 4 + part) === digest.readInt32LE(part * 4));
  }
  /** The state's number, and whether it is new. */
  add(text: string): [number, boolean] {
    const digest = createHash("sha256").update(text, "latin1").digest();
    const parts = [digest.readInt32LE(0), digest.readInt32LE(4), digest.readInt32LE(8), digest.readInt32LE(12)] as const;
    let slot = parts[0] & (this.table.length - 1);
    for (;;) {
      const id = this.table[slot]!;
      if (id < 0) break;
      if (parts.every((part, k) => this.digests.at(id * 4 + k) === part)) return [id, false];
      slot = (slot + 1) & (this.table.length - 1);
    }
    this.table[slot] = this.count;
    for (const part of parts) this.digests.push(part);
    this.count += 1;
    if (this.count * 2 > this.table.length) {
      const table = new Int32Array(this.table.length * 2).fill(-1);
      for (let id = 0; id < this.count; id += 1) {
        let at = this.digests.at(id * 4) & (table.length - 1);
        while (table[at]! >= 0) at = (at + 1) & (table.length - 1);
        table[at] = id;
      }
      this.table = table;
    }
    return [this.count - 1, true];
  }
}

function search(c: Case, seconds: number): Result {
  const known = new Known(), queue = new Queue(), parent = new Ints(), how = new Ints(), found = new Map<string, Found>();
  const labels: { text: string; inner: boolean; roll: boolean; iroll: boolean }[] = [], labelIds = new Map<string, number>();
  // The next states of state v stand from `starts` v to `starts` v + 1. `rests`: v is at rest or its next own step is a fault.
  const starts = new Ints(), next = new Ints(), by = new Ints(), rests = new Ints();
  const pathTo = (at: number): string[] => { const p: string[] = []; for (let k = at; k > 0; k = parent.at(k)) p.push(labels[how.at(k)]!.text); return p.reverse(); };
  const report = (rule: string, at: number, last: string[]): void => {
    const key = rule.replace(/\d+(?=[^:\d]|$)/g, "n").replace(/\{.*?\}/g, "…").replace(/^n/, rule[0]!);
    if (!found.has(key)) found.set(key, { rule, path: [...pathTo(at), ...last] });
  };
  const add = (s: State, from: number, label: number): number => {
    const text = JSON.stringify(s), [id, fresh] = known.add(text);
    if (fresh) { queue.push(text); parent.push(from); how.push(label); }
    return id;
  };
  add(begin(c), 0, 0);
  const until = Date.now() + seconds * 1000;
  let at = 0;
  for (; at < known.count; at += 1) {
    if ((at & 1023) === 0 && (Date.now() > until || queue.spilled > roomBytes.files || (at & 0xffff) === 0 && process.memoryUsage.rss() > roomBytes.memory)) break;
    const s = JSON.parse(queue.shift()) as State;
    let rest = finished(s);
    if (rest) { const bad = wrongAtRest(s); if (bad !== undefined) report(bad, at, []); }
    starts.push(next.length);
    for (const e of edges(c, s)) {
      // A state behind a fault is not followed: what comes after says nothing new.
      if (e.bad !== undefined) { report(e.bad, at, [e.label]); rest ||= e.inner; continue; }
      const key = `${e.label}|${e.inner}|${e.roll === true}|${e.iroll === true}`;
      let label = labelIds.get(key);
      if (label === undefined) { label = labels.length; labelIds.set(key, label); labels.push({ text: e.label, inner: e.inner, roll: e.roll === true, iroll: e.iroll === true }); }
      next.push(add(slim(c, e.to), at, label));
      by.push(label);
    }
    rests.push(rest ? 1 : 0);
  }
  const complete = at === known.count, states = known.count, depth = pathTo(Math.min(at, states - 1)).length - (complete ? 0 : 1);
  queue.close();
  if (complete) {
    starts.push(next.length);
    // Rule 7: whether every state can come to rest by itself; one whose every way ends at a fault is not counted.
    const into = new Int32Array(states + 2);
    for (let e = 0; e < next.length; e += 1) if (labels[by.at(e)]!.inner) into[next.at(e) + 2]! += 1;
    for (let v = 2; v < into.length; v += 1) into[v]! += into[v - 1]!;
    const back = new Int32Array(into[states + 1]!);
    for (let v = 0; v < states; v += 1) for (let e = starts.at(v); e < starts.at(v + 1); e += 1) if (labels[by.at(e)]!.inner) { back[into[next.at(e) + 1]!] = v; into[next.at(e) + 1]! += 1; }
    const can = new Uint8Array(states), todo = new Int32Array(states);
    let open = 0;
    for (let v = 0; v < states; v += 1) if (rests.at(v) === 1) { can[v] = 1; todo[open] = v; open += 1; }
    while (open > 0) {
      open -= 1;
      const v = todo[open]!;
      for (let e = into[v]!; e < into[v + 1]!; e += 1) { const u = back[e]!; if (can[u] === 0) { can[u] = 1; todo[open] = u; open += 1; } }
    }
    const stuck = can.indexOf(0);
    if (stuck >= 0) report("7: no way to rest from here", stuck, [`(${brief(replay(c, stuck, parent, known))})`]);
    // And no round that holds an end of a Run; it counts only when it is fair: what could happen in each of its states happens in it.
    const part = components(states, starts, next);
    const always = new Map<number, Set<string>>(), taken = new Map<number, Set<string>>(), rolls = new Map<number, [number, string, boolean]>();
    for (let v = 0; v < states; v += 1) for (let e = starts.at(v); e < starts.at(v + 1); e += 1) {
      const l = labels[by.at(e)]!, p = part[v]!;
      if ((l.roll || l.iroll) && part[next.at(e)] === p && !(rolls.get(p)?.[2] ?? false)) rolls.set(p, [v, l.text, l.roll]);
    }
    if (rolls.size > 0) for (let v = 0; v < states; v += 1) {
      const p = part[v]!;
      if (!rolls.has(p)) continue;
      const could = new Set<string>();
      if (!taken.has(p)) taken.set(p, new Set());
      for (let e = starts.at(v); e < starts.at(v + 1); e += 1) {
        const l = labels[by.at(e)]!;
        if (l.inner) could.add(l.text);
        if (part[next.at(e)] === p) taken.get(p)!.add(l.text);
      }
      const so = always.get(p);
      always.set(p, so === undefined ? could : new Set([...so].filter((k) => could.has(k))));
    }
    for (const [p, [v, label, his]] of rolls) if ([...always.get(p)!].every((k) => taken.get(p)!.has(k))) report(`7: ${his ? "W's" : "the ingress's"} Runs follow each other without progress`, v, [label, "(and round again)"]);
  }
  return { states, complete, found, depth };
}

/** The state `at`, made again from the first one along the way to it, since only its digest was kept. */
function replay(c: Case, at: number, parent: Ints, known: Known): State {
  const line: number[] = [];
  for (let k = at; k > 0; k = parent.at(k)) line.push(k);
  let s = begin(c);
  for (const id of line.reverse()) {
    const to = edges(c, s).filter((e) => e.bad === undefined).map((e) => slim(c, e.to)).find((state) => known.is(id, JSON.stringify(state)));
    if (to === undefined) throw new Error("the state is not reached again");
    s = to;
  }
  return s;
}

const brief = (s: State): string => `${s.ws.map((w, k) => `${nameOf(k)} ${w.open ? "open" : "closed"} n=${w.n} waits=${due(w)} reg=${w.reg} act=${w.act === null ? "-" : `${w.act.t}${w.act.r}`} emits=${JSON.stringify(w.emits)} hs=${w.hs.length} eff=${w.eff.length}`).join("; ")}; ` +
  `ingress n=${s.i.n} cur=${JSON.stringify(s.i.cur)} q=${s.i.q.length} wait=${s.i.wait.length} rolling=${s.i.rolling} noted=${s.i.noted}; callers ${s.callers.map((k) => `${k.x}:${k.s}`).join(" ")}`;

/** The strongly connected component of each node (Tarjan, without recursion). */
function components(n: number, starts: Ints, next: Ints): Int32Array {
  const index = new Int32Array(n).fill(-1), low = new Int32Array(n), part = new Int32Array(n).fill(-1), held = new Int32Array(n), work = new Int32Array(n), edge = new Int32Array(n);
  let count = 0, parts = 0, holds = 0, deep = 0;
  for (let root = 0; root < n; root += 1) {
    if (index[root]! >= 0) continue;
    work[0] = root; deep = 1; edge[root] = starts.at(root);
    while (deep > 0) {
      const v = work[deep - 1]!;
      if (index[v]! < 0) { index[v] = low[v] = count; count += 1; held[holds] = v; holds += 1; }
      if (edge[v]! < starts.at(v + 1)) {
        const to = next.at(edge[v]!);
        edge[v]! += 1;
        if (index[to]! < 0) { edge[to] = starts.at(to); work[deep] = to; deep += 1; } else if (part[to]! < 0) low[v] = Math.min(low[v]!, index[to]!);
      } else {
        if (low[v] === index[v]) { for (;;) { holds -= 1; const u = held[holds]!; part[u] = parts; if (u === v) break; } parts += 1; }
        deep -= 1;
        if (deep > 0) { const u = work[deep - 1]!; low[u] = Math.min(low[u]!, low[v]!); }
      }
    }
  }
  return part;
}

// The rules compared.
const today: Rules = { offer: "defer", end: "all", caller: "hold", own: false, regPasses: false, settle: "update", leaves: false, closedRecord: false, verify: false, withdraws: false, progress: "any", honest: false,
  keepsReach: false, regFirst: false, awaits: "none", anyReach: false, keepsAck: false, forgetsDeliveries: false, answerWaits: false, losesPlace: false, startUnkept: false, startByKind: false,
  numbers: false, renews: false, settles: false, nested: "inside", arrival: "halts", target: false, shares: false, direct: false, landed: false, firstVerdict: false, lateWrites: false, settlesEarly: false, asksContent: false, anyRefusal: false, goesOn: false, sends: false, marks: "none", anyHeld: false, forgetsBlindly: false, stands: false, changedWaits: false, laterHolds: false, laterPasses: false, takesUp: false, keepsPlace: false };
const v4: Rules = { ...today, offer: "refuse", end: "nothing", caller: "unconfirmed" };
const v5: Rules = { ...today, offer: "refuse", end: "registration", regPasses: true, progress: "news", honest: true };
const variants: Record<string, Rules> = {
  today, v4,
  "v5-hold": { ...v5, caller: "hold" }, "v5-carry": { ...v5, caller: "carry" }, "v5-owed": { ...v5, caller: "owed" }, "v5-fence": { ...v5, offer: "fence", caller: "hold" },
  v6: { ...v5, caller: "owed", settle: "signal", closedRecord: true, verify: true },
  v7: { ...v5, caller: "owed", leaves: true, closedRecord: true, verify: true, withdraws: true, progress: "any" },
};
// One part of v7 taken away or exchanged.
const parts: Record<string, Partial<Rules>> = {
  holdsAction: { leaves: false }, noRecord: { closedRecord: false }, noAsking: { verify: false }, noWithdrawal: { withdraws: false }, notHonest: { honest: false }, regFenced: { regPasses: false },
  news: { progress: "news" }, hold: { caller: "hold" }, carry: { caller: "carry" }, unconfirmed: { caller: "unconfirmed" }, fence: { offer: "fence", caller: "hold" }, own: { own: true }, ownHold: { own: true, caller: "hold" }, ownFence: { own: true, offer: "fence", caller: "hold" },
  endsAtOnce: { end: "nothing" }, defers: { offer: "defer" },
};
// Version 7 with both proposals and a known fault put back, by which an addition to the model shows that it finds one.
const plants: Record<string, Partial<Rules>> = {
  anyReach: { anyReach: true, keepsReach: false, verify: false }, keepsAck: { keepsAck: true }, forgetsDeliveries: { forgetsDeliveries: true },
  answerWaits: { answerWaits: true, regPasses: false, leaves: false }, losesPlace: { losesPlace: true },
  startUnkept: { startUnkept: true }, startByKind: { startByKind: true },
};
// The proposal, no part of version 7.
variants["v7+reach"] = { ...variants.v7!, keepsReach: true };
variants["today+first"] = { ...today, regFirst: true };
variants["v7+reach+first"] = { ...variants["v7+reach"]!, regFirst: true };
for (const [name, part] of Object.entries(plants)) variants[`plant-${name}`] = { ...variants["v7+reach+first"]!, ...part };
// The same as a main loop that awaits its registrations, and one that awaits its offers too.
variants["v7+reach+first+loop"] = { ...variants["v7+reach+first"]!, awaits: "registration" };
variants["plant-awaitsOffers"] = { ...variants["v7+reach+first"]!, awaits: "all" };
variants["today+loop"] = { ...today, awaits: "all", landed: true };
// The same with one of the changes taken away, or the registration's way past the fence.
const lacking: Record<string, Partial<Rules>> = {
  1: { leaves: false }, 2: { closedRecord: false }, 3: { verify: false }, 4: { withdraws: false }, 5: { honest: false }, fence: { regPasses: false }, reach: { keepsReach: false }, first: { regFirst: false },
};
for (const [name, part] of Object.entries(lacking)) variants[`less-${name}`] = { ...variants["v7+reach+first"]!, ...part };
for (const [name, part] of Object.entries(parts)) variants[`v7-${name}`] = { ...variants.v7!, ...part };

// Version 8: version 7 with its proposals, the revision of its waits as the name of what W hands out to the registry, and the shares of the ingress's Run.
const v8: Rules = { ...variants["v7+reach+first+loop"]!, numbers: true, renews: true, settles: true, nested: "behind", regPasses: false, target: true, shares: true };
variants.v8 = v8;
variants["v8+waits"] = { ...v8, arrival: "waits" };
variants["v8+carried"] = { ...v8, arrival: "carried" };
// Without the name kept over the ingress's Runs: an answer hands its registration over whoever asked first.
variants["v8+anyReach"] = { ...v8, keepsReach: false, anyReach: true };
const lacking8: Record<string, Partial<Rules>> = {
  numbers: { numbers: false }, renews: { renews: false }, settles: { settles: false }, behind: { nested: "inside" }, target: { target: false }, shares: { shares: false }, reg: { regPasses: true, shares: false },
  verify: { verify: false }, withdraws: { withdraws: false }, leaves: { leaves: false }, record: { closedRecord: false }, honest: { honest: false },
};
for (const [name, part] of Object.entries(lacking8)) variants[`v8-${name}`] = { ...v8, ...part };
// The other base: nobody but a caller waits for the ingress. W's own shard reads it, so neither the fence, an action left, its kept name, nor a question before a write is needed.
const d1: Rules = { ...v8, direct: true, verify: false, leaves: false, keepsReach: false, anyReach: true, target: false, shares: false, withdraws: false };
variants.d1 = d1;
const lackingD: Record<string, Partial<Rules>> = {
  first: { regFirst: false }, loop: { awaits: "none" }, record: { closedRecord: false }, honest: { honest: false }, settles: { settles: false }, behind: { nested: "inside" }, renews: { renews: false }, end: { end: "nothing" },
};
for (const [name, part] of Object.entries(lackingD)) variants[`d1-${name}`] = { ...d1, ...part };
variants["plantD-lateWrites"] = { ...d1, lateWrites: true };
variants["plantD-goesOn"] = { ...d1, goesOn: true };
// Today's rules with nothing changed but the way to the registry.
variants["today+read"] = { ...variants["today+loop"]!, direct: true, numbers: true, renews: true, anyReach: true, landed: false };
variants["plantD-numbers"] = { ...d1, numbers: false };
// The decided form of d1: a delivery's own Signals stay within the command; what was refused stays refused.
const d1b: Rules = { ...d1, nested: "inside", marks: "refusals" };
variants["d1b"] = d1b;
variants["d1b-sticks"] = { ...d1b, marks: "none" };
variants["d1b+anyHeld"] = { ...d1b, anyHeld: true };
// The third base: nobody reads W; it sends its waits, named, straight to its shard, which remembers for a while what it removed or refused.
const d2: Rules = { ...d1b, direct: false, sends: true, renews: false, marks: "all", offer: "fence", takesUp: true, keepsPlace: true };
variants.d2 = d2;
const lacking2: Record<string, Partial<Rules>> = {
  first: { regFirst: false }, loop: { awaits: "none" }, record: { closedRecord: false }, honest: { honest: false }, settles: { settles: false }, end: { end: "nothing" }, numbers: { numbers: false }, marks: { marks: "refusals" }, sticks: { marks: "none" },
  // The form of the review: the shard asks W where it holds no entry.
  asks: { marks: "refusals", verify: true, renews: true },
};
for (const [name, part] of Object.entries(lacking2)) variants[`d2-${name}`] = { ...d2, ...part };
variants["d2-fence"] = { ...d2, offer: "refuse" };
variants["plant2-byKind"] = { ...d2, startByKind: true };
variants["plant2-changedWaits"] = { ...d2, changedWaits: true };
variants["plant2-laterHolds"] = { ...d2, laterHolds: true };
variants["plant2-laterPasses"] = { ...d2, laterPasses: true };
variants["d2-takesUp"] = { ...d2, takesUp: false };
variants["plant2-goesOn"] = { ...d2, goesOn: true };
variants["plant2-forgetsBlindly"] = { ...d2, forgetsBlindly: true };
variants["plant2-stands"] = { ...d2, stands: true };
variants["plant2-anyHeld"] = { ...d2, anyHeld: true };
// The smallest part that could stand alone, on today's rules: the way to the registry, and nothing in W waits for an offer; then with more of the rest.
const part2: Rules = { ...variants["today+loop"]!, sends: true, numbers: true, marks: "all", anyReach: true, landed: false, regFirst: true, awaits: "registration" };
variants["part"] = part2;
variants["part-first"] = { ...part2, regFirst: false, awaits: "all" };
variants["part+end"] = { ...part2, end: "registration" };
variants["part+refuse"] = { ...part2, offer: "refuse" };
variants["part+refuse+end"] = { ...part2, offer: "refuse", end: "registration" };
variants["part+refuse+end+owed"] = { ...part2, offer: "refuse", end: "registration", caller: "owed", honest: true };
// Parts that leave today's ways as they are: a shard that remembers withdrawals, a record for what a closed instance threw, and both.
variants["part-marks"] = { ...variants["today+loop"]!, marks: "all" };
variants["part-record"] = { ...variants["today+loop"]!, closedRecord: true };
variants["part-marks-record"] = { ...variants["today+loop"]!, marks: "all", closedRecord: true };
// Without the way to the registry.
variants["part-registry"] = { ...variants["today+loop"]!, regFirst: true, awaits: "registration", offer: "refuse", end: "registration", caller: "owed", honest: true };
variants["part+refuse+end+owed+settles"] = { ...part2, offer: "refuse", end: "registration", caller: "owed", honest: true, settles: true };
// The first part that stands alone: all but the record for closed instances.
variants.first = { ...d2, closedRecord: false };
const plants8: Record<string, Partial<Rules>> = { lateWrites: { lateWrites: true, verify: true }, settlesEarly: { settlesEarly: true }, firstVerdict: { firstVerdict: true }, asksContent: { asksContent: true }, anyRefusal: { anyRefusal: true } };
for (const [name, part] of Object.entries(plants8)) variants[`plant8-${name}`] = { ...v8, ...part };

// The situations, each small enough to be searched whole.
const small: Omit<Case, "name" | "rules" | "steps"> = {
  wCallers: 2, wServer: 3, iOthers: 3, iServer: 4, room: 2, wLedger: 9, plain: 0, deliveries: 0, dA: 2,
  terms: 0, late: 0, losses: 0, evicts: 0, iRolls: 0, sRolls: 0, drops: 0, noKeys: false, always: false, commands: true,
  timeouts: 0, carries: 9, strangers: 0, wRoom: 9, notices: false, grows: false, stale: 0, forgets: 0, behind: 0, replays: 0,
  exact: false, dLedger: 9, chains: 1, unborn: [], mortal: [0], receivers: [],
};
const x = (id: string, more: Partial<Step> = {}): Step => ({ id, by: "caller", ...more });
const effect = (id: string, more: Partial<Step> = {}): Step => ({ id, by: "effect", ...more });
const start = (id: string, more: Partial<Step> = {}): Step => ({ id, by: "start", ...more });
const timer = (id: string, more: Partial<Step> = {}): Step => ({ id, by: "timer", ...more });
const situations: Record<string, Partial<Case> & { steps: Step[] }> = {
  crowd: { steps: [x("x", { throws: true }), x("y", { throws: true }), timer("t", { throws: true })], room: 1, plain: 1, iRolls: 1 },
  timers: { steps: [x("x", { throws: true }), x("y", { throws: true }), timer("t", { throws: true }), timer("u", { throws: true })], room: 1, commands: false },
  fullW: { steps: [x("x", { throws: true }), x("y", { throws: true }), effect("e", { a: 1 })], plain: 1 },
  fullWMany: { steps: [x("x", { throws: true }), x("y", { throws: true }), effect("e", { a: 1 }), effect("f", { a: 2 }), effect("g", { a: 3 })], plain: 1, commands: false },
  delivery: { steps: [x("x", { throws: true }), x("y", { a: 1 }), effect("e", { a: 3 })], deliveries: 1, plain: 1, commands: false },
  deliveryMany: { steps: [x("x", { throws: true }), x("y", { a: 1 }), effect("e", { a: 3 }), effect("f", { a: 4 }), effect("g", { a: 5 })], deliveries: 1, commands: false },
  deliveriesFull: { steps: [x("x"), x("y", { a: 1 }), effect("e", { a: 3 }), effect("f", { a: 4 }), effect("g", { a: 5 })], deliveries: 2, commands: false },
  // W is full, owes a registration behind an offer, and holds the ingress's only place: by a delivery, and by a settlement alone.
  offerFirst: { steps: [x("x", { throws: true }), x("y", { a: 1 }), timer("t", { throws: true })], deliveries: 1, room: 1, commands: false },
  offerFirstSettles: { steps: [x("x", { throws: true }), x("y"), timer("t", { throws: true }), timer("u", { throws: true }), effect("e", { a: 1 })], room: 1, commands: false },
  offerFirstExact: { steps: [x("x", { throws: true }), x("y", { a: 1 }), timer("t", { throws: true })], exact: true, deliveries: 2, room: 1, drops: 1, commands: false },
  offerFirstPair: { steps: [x("x", { throws: true }), timer("t", { throws: true }), effect("e", { a: 2 }), x("v", { k: 1, throws: true }), effect("f", { k: 1, a: 2 })], exact: true, chains: 2, wCallers: 1, wServer: 2,
    receivers: [[{ to: 1, a: 1 }], [{ to: 0, a: 1 }]], room: 1, commands: false },
  lateReg: { steps: [x("x", { a: 1 }), x("y", { a: 0 })], late: 1, iRolls: 1, sRolls: 1 },
  lateEnd: { steps: [x("x", { a: 1 }), x("y", { ends: true, throws: true })], late: 1, iRolls: 1, sRolls: 1 },
  refusedReg: { steps: [x("x", { a: 1 }), x("y", { a: 0 }), x("z")], noKeys: true, iRolls: 1 },
  ledgerOfW: { steps: [x("x", { throws: true }), x("y"), x("z")], wLedger: 1, room: 1, plain: 1 },
  insists: { steps: [x("x", { a: 1, throws: true, insists: true }), x("y", { throws: true, insists: true }), timer("t", { a: 2 })], always: true, room: 1, plain: 1, iRolls: 1 },
  insistsKilled: { steps: [x("x", { throws: true, insists: true }), x("y", { insists: true })], terms: 1, losses: 1, room: 1, plain: 1 },
  yielded: { steps: [x("x"), x("y")], wLedger: 1, losses: 1 },
  noCommit: { steps: [x("x", { throws: true }), x("y", { fails: true })], room: 1, plain: 1 },
  killed: { steps: [x("x", { throws: true }), x("y", { a: 1 })], terms: 1, room: 1, plain: 1 },
  killedLossy: { steps: [x("x", { throws: true }), x("y", { a: 1 })], terms: 1, losses: 1, room: 1, plain: 1 },
  killedLate: { steps: [x("x", { throws: true }), timer("t", { throws: true })], terms: 1, late: 1, evicts: 1, iRolls: 1, commands: false },
  busyCaller: { steps: [x("x", { a: 1, throws: true })], always: true, losses: 1 },
  mix1: { steps: [x("x", { a: 1, throws: true }), x("y", { a: 0 })], late: 1, terms: 1, iRolls: 1 },
  mix2: { steps: [x("x", { a: 1, throws: true }), effect("e", { a: 0, throws: true })], always: true, late: 1, losses: 1, sRolls: 1 },
  mix3: { steps: [x("x", { a: 1 }), x("y", { a: 0, throws: true })], always: true, late: 1, iRolls: 1, sRolls: 1, noKeys: true },
  mix4: { steps: [x("x", { throws: true }), x("y", { ends: true, throws: true })], always: true, losses: 1, iRolls: 1, room: 1, plain: 1 },
  mix5: { steps: [x("x", { a: 1, throws: true })], always: true, deliveries: 1, late: 1, terms: 1, noKeys: true },
  mix6: { steps: [x("x", { a: 1, throws: true }), timer("t", { a: 0, throws: true })], late: 1, terms: 1, evicts: 1, losses: 1, room: 1, commands: false },
  late2: { steps: [x("x", { a: 1 }), x("y", { a: 0 })], late: 2, iRolls: 1, sRolls: 1, commands: false },
  killedLate2: { steps: [x("x", { throws: true }), timer("t", { throws: true })], terms: 1, late: 2, evicts: 2, iRolls: 1, commands: false },
  haltedLate: { steps: [x("x", { a: 1 })], late: 1, iRolls: 1, noKeys: true, commands: false },
  drop1: { steps: [x("x", { a: 1, throws: true }), x("y", { a: 0 })], drops: 2, iRolls: 1, sRolls: 1, noKeys: true, room: 1, plain: 1 },
  drop2: { steps: [x("x", { throws: true }), effect("e", { a: 1, throws: true })], drops: 1, late: 1, terms: 1, evicts: 1, iRolls: 1, commands: false },
  drop3: { steps: [x("x", { a: 1, throws: true })], drops: 1, late: 1, deliveries: 1, iRolls: 1, noKeys: true },
  // Deliveries as attempts of their own. Off: a second instance, starts; keys, the shard's Run and the ingress's ledger where not named.
  again: { steps: [x("x", { a: 1 })], exact: true, deliveries: 1, drops: 1, late: 1, always: true, commands: false },
  againRoll: { steps: [x("x"), timer("t", { a: 3 })], exact: true, deliveries: 1, drops: 1, late: 1, iRolls: 1, plain: 1, commands: false },
  againBack: { steps: [x("x", { throws: true }), timer("t", { a: 0 })], exact: true, deliveries: 1, room: 1, plain: 1, commands: false },
  againStands: { steps: [timer("s", { a: 1 }), x("x", { throws: true }), timer("t", { a: 1 })], exact: true, deliveries: 1, plain: 1, commands: false },
  againFull: { steps: [x("x"), x("y", { a: 1 }), effect("e", { a: 3 })], exact: true, deliveries: 2, plain: 1, commands: false },
  againLost: { steps: [x("x"), timer("t", { a: 0 })], exact: true, deliveries: 1, drops: 1, late: 1, iRolls: 1, sRolls: 1, commands: false },
  againYields: { steps: [x("x")], exact: true, deliveries: 2, late: 1, always: true, dLedger: 1, commands: false },
  // Two instances. Off: late copies, terminations, lost answers, keys, commands.
  pair: { steps: [x("x", { throws: true }), x("v", { k: 1, throws: true })], exact: true, chains: 2, receivers: [[{ to: 1, a: 1 }], [{ to: 0, a: 1 }]], commands: false },
  pairFull: { steps: [x("x", { throws: true }), x("y"), x("v", { k: 1, throws: true }), x("w", { k: 1 })], exact: true, chains: 2, receivers: [[{ to: 1, a: 1 }], [{ to: 0, a: 1 }]], commands: false },
  pairDrain: { steps: [x("x", { throws: true }), x("v", { k: 1, throws: true }), effect("e", { a: 2 }), effect("f", { k: 1, a: 2 })], exact: true, chains: 2, wCallers: 1, wServer: 2,
    receivers: [[{ to: 1, a: 1 }], [{ to: 0, a: 1 }]], commands: false },
  cascade: { steps: [x("x", { throws: true })], exact: true, chains: 3, wCallers: 1, wServer: 2, receivers: [[{ to: 1, a: 1 }, { to: 2, a: 1 }]], iRolls: 1, plain: 1, commands: false },
  cascadeBack: { steps: [x("x", { throws: true }), effect("e", { a: 2 })], exact: true, chains: 2, wCallers: 1, wServer: 2, receivers: [[{ to: 1, a: 1, throws: true }], [{ to: 0, a: 1 }]], iRolls: 1, commands: false },
  cascadeLate: { steps: [x("x", { throws: true })], exact: true, chains: 3, wCallers: 1, wServer: 2, receivers: [[{ to: 1, a: 1 }, { to: 2 }]], iRolls: 1, late: 1, drops: 1, commands: false },
  // Starts. Off: late copies, keys, the shard's Run.
  startOf: { steps: [start("s", { a: 1, throws: true, insists: true }), x("y", { throws: true })], unborn: [0], room: 1, plain: 1, iRolls: 1 },
  startKilled: { steps: [start("s", { throws: true })], unborn: [0], terms: 1, losses: 1, always: true, room: 1, plain: 1 },
  startPopulation: { steps: [x("x", { throws: true })], exact: true, chains: 2, unborn: [1], receivers: [[{ to: 1, a: 1, throws: true, start: true }], [{ to: 0, a: 1 }]], iRolls: 1, drops: 1, commands: false },
  startPopulationKilled: { steps: [x("x", { throws: true })], exact: true, chains: 2, unborn: [1], mortal: [1], terms: 1, receivers: [[{ to: 1, a: 1, throws: true, start: true }], [{ to: 0, a: 1 }]], drops: 1, commands: false },
  // The findings of the review of the fifth design. A wait withdrawn and opened again at the same address, and what is asked meanwhile.
  reopen: { steps: [timer("t", { a: 1 }), x("y", { a: 0 }), x("z", { a: 1 })] },
  reopenLate: { steps: [x("x", { a: 1 }), x("y", { a: 0 }), x("z", { a: 1 })], late: 1, sRolls: 1, iRolls: 1, commands: false },
  reopenDelivery: { steps: [timer("t", { a: 0 }), timer("u", { a: 2 })], exact: true, deliveries: 1, drops: 1, iRolls: 1, commands: false },
  // The same closed by a delivery, whose registration goes another way than W's own.
  reopenBoth: { steps: [x("x", { a: 1 }), timer("t", { a: 1 })], exact: true, deliveries: 1, dA: 0, drops: 1, commands: false },
  withdraw: { steps: [timer("t", { a: 1 }), x("y", { a: 0 })], late: 1, iRolls: 1, sRolls: 1, drops: 1 },
  // A refusal whose answer is lost before both Runs end; one of which the ingress tells W late.
  refusedLost: { steps: [x("x", { a: 1 }), x("y")], drops: 1, iRolls: 1, sRolls: 1, noKeys: true },
  refusedLate: { steps: [x("x"), timer("t", { a: 1 })], exact: true, deliveries: 1, iRolls: 1, noKeys: true, notices: true, plain: 2, commands: false },
  // A refused registration whose instance is terminated while the ingress waits for it; an entry that would grow; an answer read before the change it is asked about.
  refusedKilled: { steps: [timer("t", { a: 1 }), x("x", { throws: true })], exact: true, deliveries: 1, terms: 1, noKeys: true, plain: 1, commands: false },
  refusedGrows: { steps: [x("x", { a: 1 }), timer("t", { a: 3 }), timer("u", { a: 0 })], exact: true, deliveries: 1, noKeys: true, grows: true, drops: 1, commands: false },
  joins: { steps: [timer("t", { a: 1 })], exact: true, deliveries: 1, drops: 1, commands: false },
  // Copies of a withdrawn registration that outlive two Runs of the shard.
  lateRolls: { steps: [x("x", { a: 1 }), x("y", { a: 0 }), x("z")], late: 1, sRolls: 2, commands: false },
  // The shard forgets the names it remembered while something handed out earlier is still on its way.
  lateForgets: { steps: [x("x", { a: 1 }), x("y", { a: 0 }), x("z")], late: 1, sRolls: 1, forgets: 1, commands: false },
  refusedForgets: { steps: [x("x", { a: 1 }), timer("t", { a: 3 })], exact: true, deliveries: 1, noKeys: true, grows: true, drops: 1, late: 1, forgets: 1, commands: false },
  reopenForgets: { steps: [x("x", { a: 1 }), timer("t", { a: 0 }), timer("u", { a: 1 })], exact: true, deliveries: 1, dA: 0, drops: 1, late: 1, forgets: 2, commands: false },
  // An instance whose clock is behind what the shard forgot last, for one turn or two.
  behind: { steps: [x("x", { a: 1 }), timer("t", { a: 3 })], exact: true, deliveries: 1, behind: 2, drops: 1, always: true, commands: false },
  behindRefused: { steps: [x("x", { a: 1 }), x("y", { a: 0 })], exact: true, deliveries: 1, behind: 2, forgets: 1, noKeys: true, commands: false },
  // Two names for the same waits, since W was replayed.
  replayed: { steps: [x("x", { a: 1 }), timer("t", { a: 0 })], exact: true, deliveries: 1, replays: 2, drops: 1, late: 1, commands: false },
  replayedRefused: { steps: [x("x", { a: 1 }), timer("t", { a: 3 })], exact: true, deliveries: 1, replays: 2, forgets: 1, noKeys: true, grows: true, commands: false },
  // The waits change again while an older one of them, opened by a delivery, is not registered yet.
  overlap: { steps: [x("x"), x("y", { a: 3 })], exact: true, deliveries: 1, dA: 1, behind: 1, commands: false },
  overlapForgets: { steps: [x("x"), x("y", { a: 3 })], exact: true, deliveries: 1, dA: 1, forgets: 1, commands: false },
  overlapReplay: { steps: [x("x")], exact: true, deliveries: 1, dA: 1, behind: 1, replays: 1, commands: false },
  // The shard holds an entry of an earlier instance with this Workflow ID, named above all that W says at first.
  stale: { steps: [x("x")], exact: true, deliveries: 1, dA: 1, stale: 5, commands: false },
  staleTwo: { steps: [x("x"), x("y", { a: 3 })], exact: true, deliveries: 1, dA: 1, stale: 5, drops: 1, commands: false },
  // New commands come while Signals wait for room.
  overtaken: { steps: [x("x", { throws: true }), x("y", { throws: true })], room: 1, plain: 2, commands: false },
  // The offer that was remembered comes again as a copy and is taken, so nothing waits for its place any more.
  overtakenCopy: { steps: [x("x", { throws: true }), x("y", { throws: true })], room: 1, plain: 1, late: 1, commands: false },
  // The shard's question runs out.
  runsOut: { steps: [x("x", { a: 1 }), x("y", { a: 0 })], timeouts: 2, commands: false },
  runsOutDelivery: { steps: [x("x")], exact: true, deliveries: 1, timeouts: 2, commands: false },
  // A caller asks for its revision: no name in the ledger, the Run's end, a sender that closed.
  asks: { steps: [x("x", { a: 1, throws: true, insists: true }), x("y", { throws: true, insists: true })], wLedger: 0, always: true, room: 1, plain: 1, commands: false },
  asksClosed: { steps: [x("x", { throws: true, insists: true }), x("y", { a: 1, insists: true })], wLedger: 1, terms: 1, always: true, room: 1, plain: 1, commands: false },
  // A caller whose answer was lost sends its input again to an instance that ended meanwhile.
  lostClosed: { steps: [x("x", { throws: true }), x("y")], terms: 1, losses: 1, always: true, room: 1, plain: 1, commands: false },
  asksWaits: { steps: [x("x", { a: 1, throws: true, insists: true }), timer("t", { a: 2 })], wLedger: 0, always: true, room: 1, plain: 1, commands: false },
  // A Signal thrown by W's own step, and a later one thrown by a delivery that the ingress already performs.
  nested: { steps: [x("v", { k: 1, throws: true }), x("x", { throws: true })], exact: true, chains: 2, receivers: [[{ to: 1, a: 1 }], [{ to: 0, a: 1, throws: true }]], commands: false },
  nestedFull: { steps: [x("v", { k: 1, throws: true }), x("x", { throws: true }), effect("e", { a: 2 })], exact: true, chains: 2, wCallers: 1, wServer: 2, receivers: [[{ to: 1, a: 1 }], [{ to: 0, a: 1, throws: true }]], iRolls: 1, commands: false },
  // The room that Signals still owed take from what arrives.
  noRoom: { steps: [x("x", { throws: true }), timer("t", { throws: true }), x("y", { throws: true })], wRoom: 1, plain: 1, room: 1, commands: false },
  noRoomFull: { steps: [x("x", { throws: true }), effect("e", { throws: true })], wRoom: 1, exact: true, deliveries: 1, wCallers: 1, wServer: 1, commands: false },
  // An action the ingress cannot carry before its first receiver answered; that one is full and owes a registration, and strangers register.
  wide: { steps: [x("x", { throws: true }), x("v", { k: 1 }), effect("e", { k: 1, a: 2 })], exact: true, chains: 3, wCallers: 1, wServer: 1, iOthers: 6, iServer: 8, carries: 1, strangers: 7,
    receivers: [[{ to: 1, a: 1 }, { to: 2 }]], commands: false },
  wideDrain: { steps: [x("x", { throws: true }), x("v", { k: 1 }), effect("e", { k: 1, a: 2 }), effect("f", { k: 1, a: 3 }), effect("g", { k: 1, a: 4 }), effect("h", { k: 1, a: 5 })], exact: true, chains: 3, wCallers: 1, wServer: 1, iOthers: 3, iServer: 6, carries: 1, strangers: 1,
    receivers: [[{ to: 1, a: 1 }, { to: 2 }]], commands: false },
  // The same with a margin smaller than the registrations of one draining Run.
  wideMargin: { steps: [x("x", { throws: true }), x("v", { k: 1 }), effect("e", { k: 1, a: 2 }), effect("f", { k: 1, a: 3 }), effect("g", { k: 1, a: 4 }), effect("h", { k: 1, a: 5 })], exact: true, chains: 3, wCallers: 1, wServer: 1, iOthers: 3, iServer: 4, carries: 1, strangers: 1,
    receivers: [[{ to: 1, a: 1 }, { to: 2 }]], commands: false },
  mixed: { steps: [x("x", { a: 1, throws: true }), x("y", { a: 0, throws: true })], terms: 1, late: 1, losses: 1, iRolls: 1, sRolls: 1, evicts: 1, room: 1, plain: 1 },
  mixedKeys: { steps: [x("x", { a: 1, throws: true }), x("y", { a: 0 }), effect("e", { a: 2, throws: true })], deliveries: 1, late: 1, iRolls: 1, noKeys: true, room: 1 },
  // Many of the rare events together, for a large machine.
  mixedReopen: { steps: [x("x", { a: 1, throws: true, insists: true }), timer("t", { a: 0 }), timer("u", { a: 1 })], exact: true, deliveries: 1, dA: 2, late: 1, forgets: 1, behind: 1, replays: 1, drops: 1, timeouts: 1, iRolls: 1, sRolls: 1, noKeys: true, notices: true, wLedger: 1, room: 1, commands: false },
  mixedNested: { steps: [x("v", { k: 1, throws: true }), x("x", { throws: true }), effect("e", { a: 2 }), timer("t", { throws: true })], exact: true, chains: 2, mortal: [0], wCallers: 1, wServer: 2,
    receivers: [[{ to: 1, a: 1 }], [{ to: 0, a: 1, throws: true }]], late: 1, drops: 1, terms: 1, timeouts: 1, iRolls: 1, commands: false },
  mixedDeliveries: { steps: [x("x", { a: 1, throws: true }), timer("t", { a: 0 })], exact: true, deliveries: 2, dA: 2, late: 1, drops: 1, losses: 1, iRolls: 1, sRolls: 1, terms: 1, plain: 1, commands: false },
  mixedPair: { steps: [x("x", { throws: true }), x("v", { k: 1, throws: true }), effect("e", { a: 2 }), effect("f", { k: 1, a: 2 })], exact: true, chains: 2, mortal: [0, 1], wCallers: 1, wServer: 2,
    receivers: [[{ to: 1, a: 1 }], [{ to: 0, a: 1 }]], late: 1, drops: 1, terms: 1, iRolls: 1, evicts: 1, commands: false },
  mixedStart: { steps: [start("s", { a: 1, throws: true, insists: true }), timer("t", { a: 0, throws: true })], exact: true, chains: 2, unborn: [0, 1], mortal: [0, 1],
    receivers: [[{ to: 1, a: 1, throws: true, start: true }], [{ to: 0, a: 2 }]], late: 1, drops: 1, losses: 1, terms: 1, iRolls: 1, room: 1, commands: false },
  lossy: { steps: [x("x", { a: 1, throws: true }), x("y", { a: 0 })], losses: 1, iRolls: 1, plain: 1, room: 1 },
};

/** What the rules proposed may still break, by situation; every other fault of theirs, and one of these that is missing, ends the program with 1. */
const expected: Record<string, Record<string, string>> = {
  first: { yielded: "4", againYields: "2", noRoom: "8", noRoomFull: "8", nested: "1", nestedFull: "1", killedLate: "2", killedLate2: "2", drop2: "2", mix6: "2" },
  d2: { yielded: "4", againYields: "2", noRoom: "8", noRoomFull: "8", nested: "1", nestedFull: "1" },
  d1b: { yielded: "4", againYields: "2", noRoom: "8", noRoomFull: "8", nested: "1", nestedFull: "1" },
  d1: { yielded: "4", againYields: "2", noRoom: "8", noRoomFull: "8" },
  // Without the nested Signal behind older ones, as recommended.
  "d1-behind": { yielded: "4", againYields: "2", noRoom: "8", noRoomFull: "8", nested: "1", nestedFull: "1" },
  v8: { yielded: "4", againYields: "2", noRoom: "8", noRoomFull: "8", wideMargin: "7" },
};
/** Where a part taken away or a fault put back has to show, and in which further situations. */
const alsoPlanted: Record<string, readonly string[]> = { "plant2-changedWaits": ["overlapForgets", "overlapReplay"] };
const planted: Record<string, [situation: string, rule: string]> = {
  "d2-fence": ["overtaken", "9"], "d2-takesUp": ["mix6", "7"], "plant2-byKind": ["startKilled", "4"], "plant2-changedWaits": ["overlap", "6"], "plant2-laterHolds": ["stale", "6"], "plant2-laterPasses": ["stale", "6"],
  "d2-first": ["offerFirstSettles", "7"], "d2-record": ["killedLate", "2"], "d2-honest": ["lostClosed", "4"], "d2-settles": ["asksClosed", "4"], "d2-end": ["reopen", "6"], "d2-numbers": ["reopenBoth", "6"],
  "d2-marks": ["lateReg", "6"], "d2-sticks": ["refusedLate", "5"], "plant2-goesOn": ["refusedLate", "6"], "plant2-anyHeld": ["joins", "6"], "plant2-forgetsBlindly": ["lateForgets", "6"], "plant2-stands": ["reopenBoth", "6"], "d1b-sticks": ["refusedLate", "5"], "d1b+anyHeld": ["joins", "6"],
  "d1-first": ["offerFirst", "7"], "d1-record": ["killedLate", "2"], "d1-honest": ["lostClosed", "4"], "d1-settles": ["asksClosed", "4"], "d1-end": ["reopen", "6"],
  "d1-renews": ["runsOut", "7"], "plantD-numbers": ["reopenBoth", "6"], "plantD-lateWrites": ["runsOut", "6"], "plantD-goesOn": ["refusedLate", "6"],
};
/** Why a result is not the expected one, `null` when it is, or when nothing is expected of it. */
function surprise(rules: string, situation: string, found: readonly string[], complete: boolean): string | null {
  const kinds = found.map((rule) => rule[0]!), may = expected[rules]?.[situation];
  if (expected[rules] !== undefined && kinds.some((kind) => kind !== may)) return "a fault nobody expected";
  const due = may ?? (planted[rules]?.[0] === situation || alsoPlanted[rules]?.includes(situation) ? planted[rules]![1] : undefined);
  return due !== undefined && complete && !kinds.includes(due) ? `the expected fault of rule ${due} is missing` : null;
}

// node protocol-model.ts <variants> <situations> [seconds in all] [brief]: names with commas, or "all"; "mix*" is every name that begins so.
const [ofRules = "all", ofSituations = "all", limit = "20", form = ""] = process.argv.slice(2);
const chosen = (list: string, name: string): boolean => list === "all" || list.split(",").some((k) => k.endsWith("*") ? name.startsWith(k.slice(0, -1)) : k === name);
const until = Date.now() + Number(limit) * 1000;
/** Today's faults by situation, `null` where the search did not end, against which every part that may stand alone is held. */
const todays = new Map<string, string[] | null>();
const against = (rules: string, situation: string, kinds: string[] | null): string | null => {
  const old = todays.get(situation);
  if (rules === "today+loop" || old === undefined) return null;
  if (old === null || kinds === null) return "not compared, a search did not end";
  const more = kinds.filter((kind) => !old.includes(kind)), less = old.filter((kind) => !kinds.includes(kind));
  return more.length > 0 ? `WORSE THAN TODAY by ${more.join(", ")}${less.length > 0 ? `, better by ${less.join(", ")}` : ""}` : less.length > 0 ? `better than today by ${less.join(", ")}` : old.length > 0 ? `red as today by ${old.join(", ")}` : "green as today";
};
if (ofRules === "list") console.log(JSON.stringify(Object.keys(situations)));
for (const [ruleName, rules] of Object.entries(variants)) for (const [name, situation] of Object.entries(situations)) {
  if (!chosen(ofRules, ruleName) || !chosen(ofSituations, name)) continue;
  const left = (until - Date.now()) / 1000;
  if (left <= 0) { console.log(`${ruleName} ${name}: not begun, no time left`); continue; }
  const began = Date.now(), { states, complete, found, depth } = search({ ...small, ...situation, name, rules }, left);
  const faults = [...found.values()], kinds = [...new Set(faults.map(({ rule, path }) => form === "brief" ? `${rule.split(":")[0]!} (${path.length - (rule.startsWith("7") ? 1 : 0)} steps)` : rule))];
  console.log(`${ruleName} ${name}: ${states} states${complete ? "" : `, NOT COMPLETE, searched whole up to ${depth} steps, rule 7 not checked`}, ${((Date.now() - began) / 1000).toFixed(1)} s, ${faults.length === 0 ? "no fault" : `breaks ${kinds.join("; ")}`}`);
  const news = surprise(ruleName, name, faults.map(({ rule }) => rule), complete);
  const sorts = complete ? [...new Set(faults.map(({ rule }) => rule[0]!))].sort() : null;
  if (ruleName === "today+loop") todays.set(name, sorts);
  const held = against(ruleName, name, sorts);
  if (held !== null) console.log(`COMPARED ${ruleName} ${name}: ${held}`);
  if (news !== null) { console.log(`UNEXPECTED in ${ruleName} ${name}: ${news}`); process.exitCode = 1; }
  if (form !== "brief") for (const { rule, path } of faults) console.log(`  ${rule}\n${path.map((p, k) => `    ${k + 1}. ${p}`).join("\n")}`);
}
