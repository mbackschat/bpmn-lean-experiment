/** Small Workflows that show what the Temporal server does, apart from anything this host does with it. */
import {
  ActivityFailure, TimeoutFailure, allHandlersFinished, condition, continueAsNew, defineQuery, defineSignal, defineUpdate, proxyActivities, setHandler,
} from "@temporalio/workflow";

/** One call of the ledger's handlers: the name it was given and the Run it ran in, counted from 1. */
export type LedgerCall = Readonly<{ name: string; run: number }>;

/** `calls` counts every call; `applied` holds a name once, however often it is offered. */
export type LedgerState = Readonly<{ run: number; applied: ReadonlyArray<string>; calls: ReadonlyArray<LedgerCall> }>;

export type LedgerInput = LedgerState & Readonly<{
  /** Whether this Run holds an Activity that is still under way when the Run ends. */
  holdsActivity: boolean;
}>;

/** What a sender's Activity offers, under an Update ID that is `name`. */
export type Offer = Readonly<{ target: string; update: "add" | "held"; name: string }>;

/** Activities on a queue of their own, each of which may stand there for `lentMs` until a Worker takes it. */
export type Lending = Readonly<{ queue: string; count: number; lentMs: number; attemptMs: number; pauseMs: number }>;

/** What came of a lent Activity; `details` are the heartbeat details its last attempt left, and `before` is whether the timeout names the end of an attempt before it. */
export type LentEnd = Readonly<{ kind: "answered"; answer: string } | { kind: "ended"; retryState: string | null; timeout: string | null; details: unknown; before: boolean }>;

export type LentActivities = { work(place: number): Promise<string> };

export type PremiseActivities = {
  /** Sends the Update of an offer and returns its answer. */
  offer(offer: Offer): Promise<string>;
  /** Ends when the test lets it. */
  linger(): Promise<void>;
};

/** Applies a name once and answers which call of which Run took it. The validator refuses names that begin with "refused". */
export const add = defineUpdate<string, [string]>("add");
/** As `add`, but answers only once `release` or `releaseAndRoll` came. */
export const held = defineUpdate<string, [string]>("held");
/** As `add`, and continues the ledger as new in the Workflow Task that answers. */
export const addAndRoll = defineUpdate<string, [string]>("addAndRoll");
export const note = defineSignal<[string]>("note");
export const release = defineSignal("release");
export const roll = defineSignal("roll");
export const releaseAndRoll = defineSignal("releaseAndRoll");
export const state = defineQuery<LedgerState>("state");

const { offer, linger } = proxyActivities<PremiseActivities>({
  startToCloseTimeout: "30s", retry: { initialInterval: "100ms", backoffCoefficient: 1 },
});

/** The target of every Update: it names what it applied, and a Run hands that to the next. */
export async function ledger(input: LedgerInput): Promise<never> {
  const { run } = input;
  const applied = [...input.applied];
  const calls = [...input.calls];
  let released = false;
  let rolling = false;
  const take = (name: string): string => {
    calls.push({ name, run });
    if (!applied.includes(name)) applied.push(name);
    return `call ${String(calls.length)} in run ${String(run)}`;
  };
  setHandler(state, () => ({ run, applied, calls }));
  setHandler(note, (name) => { take(name); });
  setHandler(release, () => { released = true; });
  setHandler(roll, () => { rolling = true; });
  setHandler(releaseAndRoll, () => { released = true; rolling = true; });
  setHandler(add, take, { validator: (name) => { if (name.startsWith("refused")) throw new Error(`${name} is refused`); } });
  setHandler(addAndRoll, (name) => { rolling = true; return take(name); });
  setHandler(held, async (name) => {
    const answer = take(name);
    await condition(() => released);
    return answer;
  });
  if (input.holdsActivity) void linger().catch(() => undefined);
  await condition(() => rolling && allHandlersFinished());
  return continueAsNew<typeof ledger>({ run: run + 1, applied, calls, holdsActivity: false });
}

/** An input as the host's client sends it (`client.ts`), answered with the Run that took it. */
export const command = defineUpdate<Readonly<{ outcome: string; code: null; revision: number }>, [unknown]>("command");

/** Takes inputs, and continues as new on `roll`. */
export async function commanded(run: number): Promise<never> {
  let rolling = false;
  setHandler(command, () => ({ outcome: "committed", code: null, revision: run }));
  setHandler(roll, () => { rolling = true; });
  await condition(() => rolling && allHandlersFinished());
  return continueAsNew<typeof commanded>(run + 1);
}

/** Offers, and with `rolls` continues as new on `roll`, its offer still under way, to offer the same again. */
export async function sender(request: Offer, rolls: boolean): Promise<string> {
  let rolling = false;
  setHandler(roll, () => { rolling = true; });
  const answer = offer(request);
  if (!rolls) return answer;
  void answer.catch(() => undefined);
  await condition(() => rolling);
  return continueAsNew<typeof sender>(request, false);
}

/** Schedules every Activity of `lending` at once and tells what came of each, in their order. */
export async function lender({ queue, count, lentMs, attemptMs, pauseMs }: Lending): Promise<ReadonlyArray<LentEnd>> {
  const { work } = proxyActivities<LentActivities>({
    taskQueue: queue, scheduleToStartTimeout: lentMs, startToCloseTimeout: attemptMs, retry: { initialInterval: pauseMs, backoffCoefficient: 1 },
  });
  return Promise.all(Array.from({ length: count }, async (_, place): Promise<LentEnd> => {
    try {
      return { kind: "answered", answer: await work(place) };
    } catch (error) {
      if (!(error instanceof ActivityFailure)) throw error;
      const timeout = error.cause instanceof TimeoutFailure ? error.cause : null;
      return { kind: "ended", retryState: error.retryState ?? null, timeout: timeout?.timeoutType ?? null, details: timeout?.lastHeartbeatDetails ?? null, before: (timeout?.failure?.cause ?? null) !== null };
    }
  }));
}
