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

export function handlers() {
  let count = 0;
  let later = null as Promise<number> | null;
  const list: number[] = [];
  const reaching = { workflowId: "" };
  const [fence, order, one, other] = [new Fence(), new Order(), kept(), kept()];
  const dropped = async (): Promise<number> => count;
  return {
    reads: () => [count, later, list.length, reaching.workflowId, fence.walked, order.last.get("chain")?.settled, one.read(), other.read()].length,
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
    begins: () => { later = Promise.resolve(1); },
  };
}
