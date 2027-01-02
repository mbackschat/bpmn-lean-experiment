/** What the outputs of a User Task make of its entries: the one account that every announcement of them is read from. */
import { OutputContext, type Envelope, type Program } from "@bpmn-lean/kernel";
import { namesInSource } from "@bpmn-lean/kernel/admission";

/** What a completion leaves in one target: the entry it passes on unchanged, `null` where it is another value, and the names that it depends on. */
export type OutputOrigin = Readonly<{ passes: string | null; reads: readonly string[]; readsAny: boolean }>;

/**
 * What each target of the outputs gets, in the order of the last ones into them, whatever the instance holds: of several outputs with
 * one target the last stays (`lastWrites` in the kernel's `hooks.ts`), one whose value cannot be computed fails the completion as a
 * whole, and a null is written like any value. Where the outputs read the scope, a later one reads what an earlier one wrote, unless an
 * input of the task holds the name (`ctxOutputReads`).
 */
export function outputOrigins({ inputs, outputs }: Pick<Envelope, "inputs" | "outputs">, options: Program["options"]): ReadonlyMap<string, OutputOrigin> {
  const written = new Map<string, OutputOrigin>();
  const readsWritten = options.outputContext === OutputContext.ActivityScope;
  const originOf = (name: string): OutputOrigin =>
    (readsWritten && !inputs.some(({ target }) => target === name) ? written.get(name) : undefined) ?? { passes: name, reads: [name], readsAny: false };
  for (const { target, source } of outputs) {
    const { plain, names, any } = namesInSource(source);
    const read = names.map(originOf);
    const origin = {
      passes: plain === null ? null : originOf(plain).passes,
      reads: [...new Set(read.flatMap(({ reads }) => reads))], readsAny: any || read.some(({ readsAny }) => readsAny),
    };
    // A new place in the order, too.
    written.delete(target);
    written.set(target, origin);
  }
  return written;
}
