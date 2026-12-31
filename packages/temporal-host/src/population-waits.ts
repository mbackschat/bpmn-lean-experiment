/**
 * What ends the wait for an instance that does not answer, for each action of the ingress's loop
 * ([population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress)). The loop does one action after the
 * other, so an action that waits for an instance holds back every Message, Signal and start of the population. The table
 * has a line for each action and no default, so that whoever adds one has to say what ends its wait. A further wait within
 * an action that has its line is nothing the compiler sees.
 */
import type { Action } from "./population.js";

export enum WaitEnd {
  /** It needs no instance's answer: the server, a deployment, a shard or a record gives it. */
  NoInstance = "noInstance",
  /** The command is refused, since it reached nobody yet (`Silences`). */
  Refused = "refused",
  /** The look goes on without the instance, since nobody can refuse a thrown Signal (`Rounds`). */
  PassedOver = "passedOver",
  /** Nothing does: the instance may have taken what it was given. Operators hear of it after 15 minutes (`populationStanding`). */
  Nothing = "nothing",
}

export const waitEnds: Readonly<Record<Action["kind"], WaitEnd>> = {
  readRecord: WaitEnd.NoInstance,
  writeRecord: WaitEnd.NoInstance,
  // Its history tells what it threw (`thrownBy`), but for a hand-off that a refused delivery named and no offer did: that waits for the instance, which operators hear after two minutes (`silent-places.ts`).
  readIntents: WaitEnd.NoInstance,
  // A Signal, which the server takes for the chain.
  settleEmit: WaitEnd.NoInstance,
  scanSignal: WaitEnd.Refused,
  scanSnapshot: WaitEnd.PassedOver,
  scanMessage: WaitEnd.Refused,
  readDeployment: WaitEnd.NoInstance,
  readRegistry: WaitEnd.NoInstance,
  scanMessageStarts: WaitEnd.NoInstance,
  scanConditionalStarts: WaitEnd.NoInstance,
  deliver: WaitEnd.Nothing,
  start: WaitEnd.Nothing,
};
