import { createPresentationModdle } from "./presentation-model.js";
import type { ModdleElement } from "./presentation-model.js";

/** What a BPMN file says of its steps, by their identifiers, which are unique in a file. */
export type StepsOfFile = Readonly<{
  /** The step's name, `null` for one without. */
  names: ReadonlyMap<string, string | null>;
  /** What each Call Activity calls, by the process's identifier or, where nothing in the file is the call's target, an expression. */
  calls: ReadonlyMap<string, string>;
  processes: ReadonlySet<string>;
}>;

/** Reads a file that the engine has taken before, so what a stricter reading would warn of says nothing about the names. */
export async function readStepsOfFile(xml: string): Promise<StepsOfFile> {
  const { rootElement, elementsById } = await createPresentationModdle().fromXML(xml, { lax: false });
  const steps = Object.entries(elementsById).filter(([, element]) => element.$instanceOf("bpmn:FlowElement"));
  return {
    names: new Map(steps.map(([id, element]) => [id, textOf(element, "name")])),
    calls: new Map(steps.flatMap(([id, element]) => {
      const called = element.$type === "bpmn:CallActivity" ? textOf(element, "calledElement") : null;
      // A qualified name in the file, whose prefix stands for the file's own namespace where it names a process of the file.
      return called === null ? [] : [[id, called.slice(called.lastIndexOf(":") + 1)]];
    })),
    processes: new Set((rootElement.rootElements ?? []).flatMap(({ $type, id }) => $type === "bpmn:Process" && id !== undefined ? [id] : [])),
  };
}

function textOf(element: ModdleElement, attribute: "calledElement" | "name"): string | null {
  const text: unknown = (element as unknown as Readonly<Record<string, unknown>>)[attribute];
  return typeof text === "string" && text.trim() !== "" ? text : null;
}
