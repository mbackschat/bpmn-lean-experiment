/** A process Workflow and another one that do nothing but look at what reached them: the first argument says what it all should be. */
interface Expecting {
  readonly expected: readonly unknown[];
}

function check(...given: readonly unknown[]): void {
  const { expected } = given[0] as Expecting;
  const got = JSON.stringify(given.slice(1));
  if (got !== JSON.stringify(expected)) throw new TypeError(`the Workflow was given ${got} beside its argument`);
}

export async function runProcess(...given: readonly unknown[]): Promise<void> { check(...given); }

export async function other(...given: readonly unknown[]): Promise<void> { check(...given); }
