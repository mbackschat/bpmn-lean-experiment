/** A Workflow under the type name of a process chain that writes a mark of each step where the server's list shows it, or leaves it out. */
import { condition, defineUpdate, makeContinueAsNewFunc, setHandler, upsertMemo, workflowInfo } from "@temporalio/workflow";

/** How the next Run comes by its memo: none is named, as the engine does it, or it is given the old one with a mark that begins again. */
export const RollMemo = { Inherited: "inherited", BegunAgain: "begunAgain" } as const;
export type RollMemo = typeof RollMemo[keyof typeof RollMemo];

/** One step, answered by its mark: the Events of the Run when the step began. A refused one is a question and leaves nothing. */
export const step = defineUpdate<number, [refused: boolean]>("step");
/** Continues as new on `taskQueue`, where no Worker need be, so that the new Run stays as the server made it. */
export const roll = defineUpdate<undefined, [memo: RollMemo, taskQueue: string]>("roll");

export async function runProcess(marked: boolean): Promise<void> {
  const note = (): number => {
    const mark = workflowInfo().historyLength;
    if (marked) upsertMemo({ mark });
    return mark;
  };
  const wish: { next: Readonly<{ memo: RollMemo; taskQueue: string }> | null } = { next: null };
  setHandler(step, note, { validator: (refused) => { if (refused) throw new Error("refused"); } });
  setHandler(roll, (memo, taskQueue) => { wish.next = { memo, taskQueue }; });
  note();
  await condition(() => wish.next !== null);
  if (wish.next === null) return;
  const { memo, taskQueue } = wish.next;
  await makeContinueAsNewFunc<typeof runProcess>({
    taskQueue, ...(memo === RollMemo.BegunAgain ? { memo: { ...workflowInfo().memo, mark: 0 } } : {}),
  })(marked);
}
