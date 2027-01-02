/** Ends every question about an instance that a person waits for, in one place, because the engine client sets none of them a limit. */
import { engineGaveNoAnswer, sendingBefore } from "@bpmn-lean/engine-api";
import type { EngineHost } from "@bpmn-lean/engine-api";
import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import type { InPersonsTime } from "@bpmn-lean/platform-contracts";

/** It only asks, so whoever gives it up has changed nothing and may ask again. */
const question = Symbol("question");

/** Why a method is not ended here. */
type Kept = Readonly<{ because: string }>;
type Methods<Host> = Readonly<Record<{ [Name in keyof Host]: Host[Name] extends (...given: never[]) => unknown ? Name : never }[keyof Host], typeof question | Kept>>;

type Parts = "processes" | "population" | "timers" | "schedules";

const sends: Kept = { because: "it changes something and is never taken back, so whoever sends it tells the person in time that its end is open" };
const ofTimers: Kept = { because: "what a person wants of a timer is stored before the engine is told. Whoever waits is told it as not confirmed in time, and the order goes on" };
const ofDeployments: Kept = { because: "deployments and starts ask it, which have windows and answers of their own, and the rounds of the server, for which nobody waits" };
const ofPlannedStarts: Kept = { because: "they belong to what is done for a planned start that is stored, which goes on once its person was told that its end is open" };

/**
 * What each call of the engine is for whoever waits for it. A new one does not compile until it stands here. The gateways of deployments,
 * starts, schedules and timers have the host without `askedForPerson` (`index.ts`), so there a line only says why nothing is ended.
 */
const calls = {
  processes: {
    start: sends, command: sends, deliver: sends, release: sends,
    observation: question, taskObservation: question, hostView: question, publication: question, describe: question, startVerdict: question,
    failing: question, instancesSince: question, endedSince: question, retentionMs: question,
  },
  population: {
    registerDeployment: sends, command: sends, standing: question, sighting: question,
    deployment: ofDeployments, deployments: ofDeployments, registered: ofDeployments, registeredVersions: ofDeployments, newestVersions: ofDeployments,
    messageStarters: ofDeployments, deploymentIds: ofDeployments, labelled: ofDeployments, result: ofDeployments, backlog: ofDeployments,
  },
  timers: { order: ofTimers, read: ofTimers },
  schedules: { create: sends, pause: sends, delete: sends, describe: ofPlannedStarts, firing: ofPlannedStarts },
} satisfies { [Part in Parts]: Methods<EngineHost[Part]> };

/** How much longer a question may be sent than its person waits, so that they are told that nobody answered, and not how the request ended. */
const sentLongerMs = 1_000;

/**
 * Asks `work`, which changes nothing, and fails once `inPersonsTime` says that the person must be told something. It is given up then, so it
 * sends nothing more; where nobody waits it keeps whatever time the work has that it belongs to.
 */
export async function askForPerson<Answer>(inPersonsTime: InPersonsTime, work: () => Promise<Answer>): Promise<Answer> {
  return await inPersonsTime(async (untilEpochMs) => untilEpochMs === Infinity ? await work() : await sendingBefore(untilEpochMs + sentLongerMs, work),
    () => { throw new DiagnosedFailure(FailureDiagnosis.EngineQuestionUnanswered); });
}

/** Whether `error` says that the engine gave no answer for now, in the person's time or at all, so that the same request may get one later. */
export function isUnanswered(error: unknown): boolean {
  return (error instanceof DiagnosedFailure && error.diagnosis === FailureDiagnosis.EngineQuestionUnanswered) || engineGaveNoAnswer(error);
}

/** `host`, whose questions fail once `inPersonsTime` says that the person must be told something. */
export function askedForPerson(host: EngineHost, inPersonsTime: InPersonsTime): EngineHost {
  const ended = <Part extends Parts>(part: Part): EngineHost[Part] => {
    const given = host[part] as unknown as Readonly<Record<string, (...asked: unknown[]) => Promise<unknown>>>;
    return Object.fromEntries(Object.entries<typeof question | Kept>(calls[part]).map(([name, kind]) => {
      const call = (...asked: unknown[]): Promise<unknown> => given[name]!(...asked);
      return [name, kind !== question ? call : (...asked: unknown[]) => askForPerson(inPersonsTime, () => call(...asked))];
    })) as unknown as EngineHost[Part];
  };
  return { ...host, processes: ended("processes"), population: { ...ended("population"), population: host.population.population }, timers: ended("timers"), schedules: ended("schedules") };
}
