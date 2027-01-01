/** One small Workflow that takes Updates, for the probe of the server's places for them. */
import { condition, defineQuery, defineSignal, defineUpdate, setHandler } from "@temporalio/workflow";

/** Remembers the name and answers how long the body was. The validator refuses names that begin with "refused". */
export const take = defineUpdate<number, [string, string]>("take");
/** Accepted at once, answered only after `letGo`. */
export const keep = defineUpdate<string, [string]>("keep");
export const letGo = defineSignal("letGo");
/** Changes nothing; its argument lets a slowed Worker notice the Task. */
export const nudge = defineSignal<[string]>("nudge");
export const names = defineQuery<readonly string[]>("names");

export async function places(): Promise<void> {
  const taken: string[] = [];
  let free = false;
  setHandler(names, () => taken);
  setHandler(nudge, () => undefined);
  setHandler(letGo, () => { free = true; });
  setHandler(take, (name, body) => {
    taken.push(name);
    return body.length;
  }, { validator: (name: string, _body: string) => { if (name.startsWith("refused")) throw new Error(`${name} is refused`); } });
  setHandler(keep, async (name) => {
    taken.push(name);
    await condition(() => free);
    return name;
  });
  await condition(() => false);
}
