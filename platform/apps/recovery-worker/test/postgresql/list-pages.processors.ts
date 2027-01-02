/**
 * Who uses the processors of the computer that the trial runs on, and how long somebody waited for one. All of it is what Linux counts itself: `/proc/stat` for the computer,
 * `/proc/<pid>/stat` for the time of a program with all its threads, and `/proc/<pid>/schedstat` for how long a thread ran and how long it stood ready and got no
 * processor. PostgreSQL runs in a container, where its processes have other numbers than here. `/proc/<pid>/status` has both.
 */
import { readFileSync, readdirSync } from "node:fs";
import { join } from "node:path";

/** What the computer did with the time of all its processors since it began, in hundredths of a second. `steal` is what it did not get from the one that it runs on. */
type Computer = Readonly<{ used: number; steal: number; all: number; processors: number; /** What it did for the disk and the network when they called, which Linux counts for no program. */ called: number }>;
export type Use = Readonly<{
  /** Of all processors together, 1 for all of them busy all the time. */ share: number; steal: number; processors: number;
  /** Of one processor, the largest first. */ programs: readonly (readonly [string, number])[];
  /** Of one processor: what the computer did when the disk and the network called, what programs took that began and ended between two looks, and what is left then without a name. */ called: number; unseen: number; nameless: number;
  /** The most memory of its own that one process of PostgreSQL had, in MB, by what it is for, and how many of them there were at the same time. */ memory: readonly (readonly [string, number, number])[];
}>;
/** In milliseconds since the program began. */
export type Waited = Readonly<{ ranMs: number; waitedMs: number }>;

const textOf = (path: string): string | null => {
  try {
    return readFileSync(path, "utf8");
  } catch {
    // The program has ended since.
    return null;
  }
};

/** The numbers of the programs on this computer by those that they have in their container. */
export function inContainers(name: string, root = "/proc"): ReadonlyMap<number, number> {
  const found = new Map<number, number>();
  for (const entry of readdirSync(root)) {
    if (!/^\d+$/u.test(entry) || textOf(join(root, entry, "comm"))?.trim() !== name) continue;
    const numbers = /^NSpid:\s+(.*)$/mu.exec(textOf(join(root, entry, "status")) ?? "")?.[1]?.split(/\s+/u) ?? [];
    if (numbers.length > 1) found.set(Number(numbers.at(-1)), Number(entry));
  }
  return found;
}

/** What the first thread of a program had and waited for, which for PostgreSQL is all and for Node what answers. `null` where the computer does not tell. */
export function waitedOf(pid: number | "self", root = "/proc"): Waited | null {
  const [ran, waited] = (textOf(join(root, String(pid), "schedstat")) ?? "").trim().split(" ").map(Number);
  return ran === undefined || waited === undefined || Number.isNaN(ran) || Number.isNaN(waited) ? null : { ranMs: ran / 1e6, waitedMs: waited / 1e6 };
}

/** The processor time of a program with all its threads, in hundredths of a second, and when it began, since a number is given again. */
function timeOf(pid: string, root: string): Readonly<{ name: string; used: number; began: string; /** What those of its children had taken that ended. */ ofEnded: number }> | null {
  const text = textOf(join(root, pid, "stat"));
  if (text === null) return null;
  const end = text.lastIndexOf(")");
  const fields = text.slice(end + 2).split(" ");
  return { name: text.slice(text.indexOf("(") + 1, end), used: Number(fields[11]) + Number(fields[12]), ofEnded: Number(fields[13]) + Number(fields[14]), began: fields[19]! };
}

function computer(root: string): Computer {
  const text = readFileSync(join(root, "stat"), "utf8");
  const [user, nice, system, idle, iowait, irq, softirq, steal] = /^cpu +(.*)$/mu.exec(text)![1]!.split(" ").map(Number) as [number, number, number, number, number, number, number, number];
  const used = user + nice + system + irq + softirq;
  return { used, steal, all: used + idle + iowait + steal, processors: text.match(/^cpu\d+ /gmu)!.length, called: irq + softirq };
}

/** Watches from its making until `stop`. `names` are those of the trial's own programs by their numbers, and `backends` what PostgreSQL's are for, by their numbers in the container. */
export class ProcessorUse {
  readonly #names: () => ReadonlyMap<number, string>;
  readonly #backends: () => Promise<ReadonlyMap<number, string>>;
  readonly #root: string;
  readonly #before: Computer;
  readonly #beganAt = performance.now();
  /** What each program had used when it was seen last. What one had before it was seen first is not of this time, unless it began since. */
  readonly #seen = new Map<string, number>();
  readonly #used = new Map<string, number>();
  /** What the ended children of each program had taken when it was seen last. A parent gets the whole time of a child, also of one that was seen before it ended. */
  readonly #ofEnded = new Map<string, number>();
  #endedWith = 0;
  /** The time of each program that was there at the last look. */
  #there = new Map<string, number>();
  #goneWith = 0;
  readonly #memory = new Map<string, readonly [number, number]>();
  readonly #timer: ReturnType<typeof setInterval>;
  #looking: Promise<void>;
  #failure: unknown;

  constructor(names: () => ReadonlyMap<number, string>, backends: () => Promise<ReadonlyMap<number, string>>, root = "/proc") {
    [this.#names, this.#backends, this.#root, this.#before] = [names, backends, root, computer(root)];
    this.#looking = this.#look(true);
    this.#timer = setInterval(() => { this.#looking = this.#looking.then(async () => { await this.#look(false); }); }, 2_000);
  }

  async #look(isFirst: boolean): Promise<void> {
    try {
      const own = this.#names();
      const inContainer = new Map([...inContainers("postgres", this.#root)].map(([inside, outside]) => [outside, inside]));
      const backends = await this.#backends();
      const now = new Map<string, number[]>();
      const there = new Map<string, number>();
      for (const entry of readdirSync(this.#root)) {
        if (!/^\d+$/u.test(entry)) continue;
        const time = timeOf(entry, this.#root);
        if (time === null) continue;
        const key = `${entry} ${time.began}`;
        const inside = inContainer.get(Number(entry));
        const name = own.get(Number(entry)) ?? (inside === undefined ? `others: ${time.name}` : `PostgreSQL for ${backends.get(inside) ?? "what has ended since"}`);
        const more = time.used - (this.#seen.get(key) ?? (isFirst ? time.used : 0));
        this.#seen.set(key, time.used);
        there.set(key, time.used);
        this.#endedWith += Math.max(0, time.ofEnded - (this.#ofEnded.get(key) ?? time.ofEnded));
        this.#ofEnded.set(key, time.ofEnded);
        this.#used.set(name, (this.#used.get(name) ?? 0) + more);
        const ownMemory = inside === undefined ? undefined : /^RssAnon:\s+(\d+) kB$/mu.exec(textOf(join(this.#root, entry, "status")) ?? "")?.[1];
        if (ownMemory !== undefined) now.set(name, [...now.get(name) ?? [], Number(ownMemory) / 1_024]);
      }
      for (const [key, used] of this.#there) if (!there.has(key)) this.#goneWith += used;
      this.#there = there;
      for (const [name, sizes] of now) {
        const [most, processes] = this.#memory.get(name) ?? [0, 0];
        this.#memory.set(name, [Math.max(most, ...sizes), Math.max(processes, sizes.length)]);
      }
    } catch (error: unknown) {
      this.#failure = error;
    }
  }

  async stop(): Promise<Use> {
    clearInterval(this.#timer);
    await this.#looking;
    await this.#look(false);
    if (this.#failure !== undefined) throw new Error("the processors could not be watched", { cause: this.#failure });
    const after = computer(this.#root);
    const [all, hundredths] = [after.all - this.#before.all, (performance.now() - this.#beganAt) / 10];
    const inSum = (after.used - this.#before.used) / hundredths;
    const [called, unseen] = [(after.called - this.#before.called) / hundredths, Math.max(0, this.#endedWith - this.#goneWith) / hundredths];
    return {
      called, unseen, nameless: inSum - called - unseen - [...this.#used.values()].reduce((sum, used) => sum + used, 0) / hundredths,
      share: (after.used - this.#before.used) / all, steal: (after.steal - this.#before.steal) / all, processors: after.processors,
      programs: [...this.#used].map(([name, used]) => [name, used / hundredths] as const).toSorted(([, one], [, other]) => other - one),
      memory: [...this.#memory].map(([name, [most, processes]]) => [name, most, processes] as const),
    };
  }
}
