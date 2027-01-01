// The Workflow of the trial: no BPMN, only what a step leaves at Temporal. Every step writes the mark into the memo, as the product does
// today (`../src/change-mark.ts`), and, where it is asked to, its time as search attributes: at most every 5 seconds, as the design says.
import { condition, defineUpdate, setHandler, upsertMemo, upsertSearchAttributes } from "@temporalio/workflow";

const paceMs = 5_000;
const attributes = {
  time: (now) => ({ key: { name: "StepTime", type: "DATETIME" }, value: new Date(now) }),
  ms: (now) => ({ key: { name: "StepMs", type: "INT" }, value: now }),
  text: (now) => ({ key: { name: "StepText", type: "KEYWORD" }, value: new Date(now).toISOString() }),
  slot: (now) => ({ key: { name: "StepSlot", type: "INT" }, value: Math.floor(now / paceMs) }),
};

export async function runProcess(first) {
  const steps = [];
  let [written, over] = [0, false];
  const step = ({ kinds }) => {
    const now = Date.now();
    steps.push({ mark: steps.length + 1, time: now });
    upsertMemo({ changeMark: steps.length });
    if (kinds.length === 0 || now - written < paceMs) return;
    upsertSearchAttributes(kinds.map((kind) => attributes[kind](now)));
    written = now;
  };
  setHandler(defineUpdate("step"), (asked) => {
    step(asked);
    over = asked.last === true;
    return steps;
  });
  step(first);
  await condition(() => over);
}
