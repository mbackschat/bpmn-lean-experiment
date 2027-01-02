/** Handlers that write, each in a way of its own, and one that only reads, for `validators-write-nothing.test.ts`. None is a test's own code by what its module holds. */
class Fence {
  walked: object | null = null;
  walk(): void { this.walked = {}; }
}
class Order {
  readonly last = new Map([["chain", { settled: false }]]);
}
function kept() {
  let value: object | null = null;
  return { read: () => value, keep: () => { value = {}; } };
}

const broken = (): never => { throw new Error("no value"); };

export function handlers() {
  let count = 0;
  let turned = false;
  let later = null as Promise<number> | null;
  const list: number[] = [];
  const reaching = { workflowId: "" };
  const early = { chains: new Set<string>() };
  const rooms = [new Map<string, number>()];
  const odd = {
    breaks: false,
    get value(): number { return this.breaks ? broken() : 0; },
  };
  const [fence, order, one, other] = [new Fence(), new Order(), kept(), kept()];
  const dropped = async (): Promise<number> => count;
  return {
    reads: () => [count, later, list.length, reaching.workflowId, fence.walked, order.last.get("chain")?.settled, one.read(), other.read(), early.chains.size, rooms.length, odd.value].length,
    counts: () => { count += 1; },
    lengthens: () => { list.push(1); },
    learns: () => { reaching.workflowId = "chain"; },
    walks: () => { fence.walk(); },
    settles: () => { order.last.get("chain")!.settled = true; },
    keeps: () => { one.keep(); },
    "keeps in another made alike": () => { other.keep(); },
    drops: () => { void dropped(); },
    refuses: () => {
      count += 1;
      throw new Error("refused");
    },
    joins: () => { early.chains.add("chain"); },
    fills: () => { rooms[0]!.set("chain", 1); },
    /** From then on a comparison fails that reads `odd`, which is no fault of a handler. */
    breaks: () => { odd.breaks = true; },
    turns: () => { turned = true; },
    /** Writes only once an accepted handler did. */
    "counts once turned": () => { if (turned) count += 1; },
    begins: () => { later = Promise.resolve(1); },
  };
}
