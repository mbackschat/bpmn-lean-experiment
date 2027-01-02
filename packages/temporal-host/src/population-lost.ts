/**
 * What a population does without a deployment it registered whose Workflow nobody can read any more (`askDeployment`), pure
 * ([population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress), Deployment row). Which root starts it had is
 * known to that Workflow alone, so a command that a start of it may decide is refused before it reaches anybody, never
 * decided as if there were none. The cascade of a step that committed cannot be refused: it reaches everybody else, and the
 * command's answer says that a deployment could not be asked. An instance whose Signal it was gets no answer, so the ingress
 * remembers it (`signal-notices.ts`). Each scan finds the lost deployments anew; the ingress keeps no list of them, so
 * nothing has to be undone once a later version of the key is current.
 */
import { canonicalBytes } from "./capacity.js";
import type { Answer, Phase } from "./population.js";

/** A deployment that is lost, where a command or a start needs it. */
export const deploymentLostCode = "host.population.deploymentLost";

/** The deployments a scan named and could not ask: how many, and the lowest ordinal among them. */
export interface LostDeployments {
  readonly count: number;
  readonly first: number;
}

/** What a scan's answer holds of the lost deployments; without the member it could ask every deployment it named. */
export interface AskedDeployments {
  readonly lost?: LostDeployments;
}

/** What a scan's answer that holds `held` holds once it found `deploymentId` lost too. */
export function withLost(held: AskedDeployments, deploymentId: number): AskedDeployments {
  return bothLost(held, { lost: { count: 1, first: deploymentId } });
}

/** What two parts of one scan hold together, which name different deployments. */
export function bothLost({ lost: one }: AskedDeployments, { lost: other }: AskedDeployments): AskedDeployments {
  if (one === undefined) return other === undefined ? {} : { lost: other };
  return { lost: other === undefined ? one : { count: one.count + other.count, first: Math.min(one.first, other.first) } };
}

/** Whether `given` is the scan of a command that a start of a lost deployment might decide. */
export function lacksDeployment(given: Answer): boolean {
  return "lost" in given && given.lost !== undefined;
}

/** What a cascade's answer says of the deployments its Signals could not ask: those of the Signal that lacked the most. */
export function mostLost(held: LostDeployments | null, snapshot: AskedDeployments): LostDeployments | null {
  return snapshot.lost === undefined || (held !== null && held.count >= snapshot.lost.count) ? held : snapshot.lost;
}

/** The member of a command's answer that its finished fan-out `phase` gives. */
export function lostDeploymentsOf(phase: Phase<unknown>): { readonly lostDeployments?: LostDeployments } {
  return phase.kind === "fanOut" && phase.lost !== null ? { lostDeployments: phase.lost } : {};
}

/** The most bytes that member adds, whatever its two numbers. */
export const lostDeploymentsBytes = canonicalBytes({ chain: null, lostDeployments: { count: Number.MAX_SAFE_INTEGER, first: Number.MAX_SAFE_INTEGER } }) -
  canonicalBytes({ chain: null });

/** Why a Timer start of a lost registered deployment does not fire: a later deployment is `current` for its key, or it is lost. */
export function lostTimerRefusal(current: boolean): string {
  return current ? deploymentLostCode : "timer-start-superseded";
}
