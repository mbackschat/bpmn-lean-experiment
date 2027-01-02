/**
 * The witnesses of a round of joins (docs/kernel/semantics/FLOW-SEMANTICS-SPEC.md, DC16), shared by its kernel test
 * (`join-round.test.ts`) and the schedule oracle (`packages/differential/test/schedule-oracle.test.ts`): models where two
 * joins are ready at one rest and the drain of one changes what the other would do, so firing one and draining it before
 * the next commits two results. Each takes the two joins' names, since a round fires in the order of its join slots.
 */
import {
  activity, end, eventEnvelope, flow, gateway, model, start, userWork, writer,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const present = (name: string): Json => ({ simpleBoolean: { body: { isPresent: { name } } } });
const inclusive = (candidates: string[] = [], fallback: string | null = null): Json => ({ inclusive: { candidates, default: fallback } });
const exclusive = (candidates: string[], fallback: string): Json => ({ exclusive: { candidates, default: fallback } });

/**
 * `writes` holds `A`'s arrival and leads to the Sub-Process `W`, which writes `x`; `reads` holds the start's and takes `C`
 * only where `x` is present. `U` leaves toward the End, so both are ready at once, before `W` runs.
 */
export const writeBesideCondition = (writes: string, reads: string) => {
  const [written, writtenFlows] = writer("W", "x", "w");
  return model([
    start("S"), activity("A", userWork()), activity("U", userWork()), gateway("X", exclusive(["x1", "x2"], "x3")),
    gateway(writes, inclusive()), gateway(reads, inclusive(["r1"], "r2")), ...written, activity("C", userWork()), end("E"),
  ], [
    flow("s1", "S", "A"), flow("s2", "S", reads), flow("s3", "S", "U"), flow("a", "A", writes), flow("u", "U", "X"),
    flow("x1", "X", writes, present("a")), flow("x2", "X", reads, present("b")), flow("x3", "X", "E"),
    flow("w1", writes, "W"), flow("w2", "W", "E"), ...writtenFlows,
    flow("r1", reads, "C", present("x")), flow("r2", reads, "E"), flow("c", "C", "E"),
  ]);
};

/**
 * `job` is asynchronous before: once its job ran it holds the arrival on `m2`, and `feeder` leads through the merge `M` to
 * the same flow. The second arrival stands as a job, which reaches every incoming flow of `job`.
 */
export const jobReachesJoin = (job: string, feeder: string) => model([
  start("S"), activity("U", userWork()), gateway("M", exclusive([], "m2")), gateway("X", exclusive(["x1", "x2"], "x3")),
  gateway(feeder, inclusive()), gateway(job, inclusive(), { envelope: eventEnvelope({ asyncBefore: true }) }), end("E"),
], [
  flow("s1", "S", "M"), flow("s2", "S", "U"), flow("s3", "S", feeder), flow("u", "U", "X"),
  flow("x1", "X", feeder, present("a")), flow("x2", "X", job, present("b")), flow("x3", "X", "E"),
  flow("k", feeder, "M"), flow("m2", "M", job), flow("j", job, "E"),
]);

/**
 * `fed` holds the start's arrival and the one through the three Manual Tasks; `feeder` leads a second one to the same flow
 * `m2` through the merge `M`, a shorter path, so its place among the arrivals on `m2` is before the first one's.
 */
export const arrivalBesideRound = (feeder: string, fed: string) => model([
  start("S"), activity("G0", "manual"), activity("G1", "manual"), activity("G2", "manual"), gateway(feeder, "parallel"),
  gateway("M", exclusive([], "m2")), gateway(fed, "parallel"), end("E"),
], [
  flow("p1", "S", feeder), flow("p2", "S", feeder), flow("g0", "S", "G0"), flow("g1", "G0", "G1"), flow("g2", "G1", "G2"),
  flow("g3", "G2", "M"), flow("p4", "S", fed), flow("k", feeder, "M"), flow("m2", "M", fed), flow("e", fed, "E"),
]);
