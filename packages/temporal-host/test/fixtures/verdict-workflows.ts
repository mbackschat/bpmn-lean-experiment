/**
 * A process Workflow and another one that do nothing but look at what reached them: the first argument says what it all should
 * be. One that `waits` goes on for ever and takes the Update `step`, whose argument says what its validator does.
 */
import { ApplicationFailure, condition, defineUpdate, setHandler } from "@temporalio/workflow";

interface Expecting {
  readonly expected: readonly unknown[];
  readonly waits?: boolean;
}

/** What the validator of `step` does: it lets the Update through, refuses it with a failure of the type given, or breaks. */
export type Validating = { readonly refuses: string } | "takes" | "breaks" | "fills the stack";

const step = defineUpdate<string, [Validating]>("step");
const deeper = (depth: number): number => deeper(depth + 1) + 1;

function check(...given: readonly unknown[]): void {
  const { expected } = given[0] as Expecting;
  const got = JSON.stringify(given.slice(1));
  if (got !== JSON.stringify(expected)) throw new TypeError(`the Workflow was given ${got} beside its argument`);
}

export async function runProcess(...given: readonly unknown[]): Promise<void> {
  check(...given);
  if ((given[0] as Expecting).waits !== true) return;
  setHandler(step, () => "taken", { validator: (asked) => {
    if (asked === "breaks") throw new TypeError("the value 4711 fits no variant");
    if (asked === "fills the stack") deeper(0);
    if (typeof asked === "object") throw ApplicationFailure.create({ message: "4711", type: asked.refuses, nonRetryable: true });
  } });
  await condition(() => false);
}

export async function other(...given: readonly unknown[]): Promise<void> { check(...given); }
