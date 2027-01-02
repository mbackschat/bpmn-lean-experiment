/**
 * The drivers of a population's Timer starts in one process, for the in-memory host: they act when their test calls `run`, one call at
 * a time. They decide and count as on Temporal, but of what only Temporal has, a test sees nothing here: a command that throws is a
 * lost answer at once, where Temporal repeats it; no answer is ever pending or too early; no driver is ended from outside or
 * forgotten; and the next date after an order is `null` until `run`.
 */
import { timerDriverWorkflowId } from "./population-address.js";
import { deploymentLostCode } from "./population-lost.js";
import { TimerVerdictKind, type PopulationPort, type TimerVerdict, type Wire } from "./port.js";
import type { PopulationHost } from "./process-port.js";
import { timerDates } from "./timer-dates.js";
import {
  TimerDriverState, TimerStepKind, answered, asked, beginDriver, commandOf, looked, nextStep, ordered, viewOf,
  type TimerDate, type TimerDriver, type TimerDriverView, type TimerName, type TimerOrder,
} from "./timer-driver.js";
import type { TimerHost, TimerOrdered } from "./timer-host.js";

export interface MemoryTimerHost extends TimerHost {
  /** Has every driver do what it can at the host clock, as a Worker would: until each sleeps, is held or ended. Answers how many dates were asked for. */
  run(): Promise<number>;
}

type Port = Pick<PopulationPort<unknown, unknown, unknown>, "nextTimerOccurrence" | "timerStartIndex" | "timerVerdict">;

export class MemoryTimers implements MemoryTimerHost {
  private readonly drivers = new Map<string, { readonly name: TimerName; driver: TimerDriver }>();

  constructor(
    private readonly port: Port,
    private readonly population: (name: string) => Pick<PopulationHost, "command">,
    private readonly summary: (name: TimerName) => Wire | null,
    private readonly now: () => number,
  ) {}

  async order(name: TimerName, order: TimerOrder): Promise<TimerOrdered | null> {
    const held = this.held(name);
    if (held === undefined) {
      if (order.revision !== 0 || order.state === TimerDriverState.Replaced) return null;
      const driver = beginDriver(order.state);
      this.drivers.set(key(name), { name: { ...name }, driver });
      return { taken: true, view: viewOf(driver) };
    }
    const next = ordered(held.driver, order, this.now());
    if (next !== null) held.driver = next;
    return { taken: next !== null, view: viewOf(held.driver) };
  }

  async read(name: TimerName): Promise<TimerDriverView | null> {
    const held = this.held(name);
    if (held === undefined) return null;
    const view = viewOf(held.driver);
    const summary = view.state === TimerDriverState.Held ? this.summary(name) : null;
    return summary === null ? view : { ...view, nextDueMs: this.port.nextTimerOccurrence(summary, name.startEvent, this.now()) };
  }

  async run(): Promise<number> {
    let dates = 0;
    for (const held of this.drivers.values()) {
      for (let step = nextStep(held.driver, this.now()); ; step = nextStep(held.driver, this.now())) {
        if (step.kind === TimerStepKind.Look) {
          const summary = this.summary(held.name);
          held.driver = looked(held.driver, step.look, summary === null ? { lacks: deploymentLostCode } : timerDates(this.port, summary, held.name, step.look));
        } else if (step.kind === TimerStepKind.Ask) {
          held.driver = asked(held.driver, step.date);
          const verdict = await this.verdictOn(held.name, step.date);
          held.driver = answered(held.driver, verdict, this.now());
          dates += 1;
        } else break;
      }
    }
    return dates;
  }

  private async verdictOn({ population, deploymentId, startEvent }: TimerName, date: TimerDate): Promise<TimerVerdict> {
    try {
      const answer = await this.population(population).command("timerStart", { commandId: commandOf(date), deploymentId, startEvent, dueMs: date.dueMs });
      return "refused" in answer ? { kind: TimerVerdictKind.Refused, code: answer.refused } : this.port.timerVerdict(answer.resolution);
    } catch {
      return { kind: TimerVerdictKind.AnswerLost };
    }
  }

  private held(name: TimerName) {
    return this.drivers.get(key(name));
  }
}

const key = ({ population, deploymentId, startEvent }: TimerName): string => timerDriverWorkflowId(population, deploymentId, startEvent);
