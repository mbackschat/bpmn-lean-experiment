/** The Processes of the run-record measurement: User Tasks that come back to themselves, each round of a size that is chosen. */
import type { JsonValue } from "../../src/port.ts";
import { wireProgram } from "./boundary-sequence.ts";
import { flows, service, user } from "./service-tasks.ts";

/**
 * `callers` User Tasks `T1`.. beside one another, each of which comes back by way of `steps` Tasks without work, about 370
 * bytes of publication each, until the Message `Stop`, which nobody sends. `held` puts the Service Task `Slow` beside them.
 */
export function loops(callers: number, steps: number, held = false): Promise<JsonValue> {
  const pairs: (readonly [string, string])[] = [["Start", "Split"]];
  const parts = [`<bpmn:parallelGateway id="Split"/>`];
  for (let caller = 1; caller <= callers; caller += 1) {
    const n = String(caller);
    const passed = Array.from({ length: steps }, (_, step) => `N${n}x${String(step)}`);
    const way = [`Again${n}`, `T${n}`, ...passed, `Again${n}`];
    parts.push(`<bpmn:exclusiveGateway id="Again${n}"/>`, user(`T${n}`), ...passed.map((id) => `<bpmn:task id="${id}"/>`),
      `<bpmn:boundaryEvent id="Out${n}" attachedToRef="T${n}"><bpmn:messageEventDefinition id="OutD${n}" messageRef="Stop"/></bpmn:boundaryEvent>`);
    pairs.push(["Split", `Again${n}`], [`Out${n}`, "End"], ...way.slice(1).map((to, index) => [way[index]!, to] as const));
  }
  if (held) {
    parts.push(service("Slow"));
    pairs.push(["Split", "Slow"], ["Slow", "End"]);
  }
  return wireProgram("message", ["Stop"], [...parts, flows(...pairs)].join(""));
}
