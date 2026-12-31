import { text } from "./decision-file-platform.ts";

export type CallingProcess = Readonly<{ id: string; calls?: readonly string[] }>;

/** The file of processes that call others, inside the file or outside it, one after the other. */
export function callingFile(...processes: readonly CallingProcess[]): Uint8Array {
  const body = processes.map(({ id, calls = [] }) => {
    const calling = calls.map((called, at) => `<callActivity id="${id}_C${String(at)}" calledElement="${called}"/>`);
    const nodes = [`<startEvent id="${id}_S"/>`, ...calling, `<endEvent id="${id}_E"/>`];
    const ids = [`${id}_S`, ...calls.map((_called, at) => `${id}_C${String(at)}`), `${id}_E`];
    const flows = ids.slice(1).map((target, at) => `<sequenceFlow id="${id}_F${String(at)}" sourceRef="${ids[at]!}" targetRef="${target}"/>`);
    return `<process id="${id}" isExecutable="true">${[...nodes, ...flows].reduce((all, one) => all + one)}</process>`;
  }).reduce((all, one) => all + one);
  return text(`<?xml version="1.0" encoding="UTF-8"?><definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" ` +
    `id="D" targetNamespace="urn:t">${body}</definitions>`);
}
