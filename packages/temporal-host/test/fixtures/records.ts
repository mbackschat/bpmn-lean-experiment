/**
 * The ingress's driver stepped by hand where no command has a record yet and each is written at once
 * (`population-record.ts`), for tests of what a command does between the two.
 */
import type { Answer } from "../../src/population.ts";
import type { PopulationPort } from "../../src/port.ts";

type Driver = typeof import("../../src/population.ts");
type Frame = import("../../src/population-carry.ts").IngressFrame;
type State<M> = import("../../src/population.ts").IngressState<M>;

/** `advance` past every look for a record and every write of one. */
export function advancedPastRecords<P, S, M>(driver: Driver, port: PopulationPort<P, S, M>, frame: Frame, initial: State<M>, atMs: number): ReturnType<typeof driver.advance<P, S, M>> {
  for (let state = initial; ;) {
    const [next, action] = driver.advance(port, frame, state, atMs);
    if (action?.kind !== "readRecord" && action?.kind !== "writeRecord") return [next, action];
    state = driver.answer(port, frame, next, action.kind === "readRecord" ? { kind: "record", record: null } : { kind: "recorded", record: action.record }, 0);
  }
}

/** `answer`, and the record of the command it answered written. */
export function answeredAndRecorded<P, S, M>(driver: Driver, port: PopulationPort<P, S, M>, frame: Frame, state: State<M>, given: Answer, receivers: number): State<M> {
  const next = driver.answer(port, frame, state, given, receivers);
  const phase = next.current?.phase;
  return phase?.kind === "record" ? driver.answer(port, frame, next, { kind: "recorded", record: phase.record }, receivers) : next;
}
