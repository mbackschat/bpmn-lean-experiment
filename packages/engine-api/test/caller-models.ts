/** Models of a Process and of one that calls it from another document, as the versions a platform stores and deploys. */
import type { EngineDeploymentRequest, EngineHost, EngineProfile } from "@bpmn-lean/engine-api";

import { limits, sha256, standardProfile } from "./support.ts";

export type Call = Readonly<{ target: string; binding?: string }>;

const startEvents = {
  none: `<startEvent id="S"/>`,
  timer: `<startEvent id="S"><timerEventDefinition><timeDuration>PT1S</timeDuration></timerEventDefinition></startEvent>`,
  message: `<startEvent id="S"><messageEventDefinition messageRef="M"/></startEvent>`,
} as const;

/** A document of the Process `key`, which begins at a start Event of the kind `start`, waits in a User Task `task` and then makes `call`. */
export const document = (key: string, call: Call | null = null, task = "T", start: keyof typeof startEvents = "none"): Uint8Array => {
  const nodes = [startEvents[start], `<userTask id="${task}"/>`,
    ...call === null ? [] : [`<callActivity id="C" calledElement="${call.target}"${call.binding === undefined ? "" : ` camunda:calledElementBinding="${call.binding}"`}/>`],
    `<endEvent id="E"/>`];
  const ids = nodes.map((node) => /id="(\w+)"/u.exec(node)![1]!);
  return new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?><definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL"
    xmlns:t="urn:test" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="D" targetNamespace="urn:test">${start === "message" ? `<message id="M" name="ordered"/>` : ""}<process id="${key}" isExecutable="true">${nodes.join("")}
    ${ids.slice(1).map((target, index) => `<sequenceFlow id="F${String(index)}" sourceRef="${ids[index]!}" targetRef="${target}"/>`).join("")}</process></definitions>`);
};

export const version = async (host: EngineHost, key: string, number: number, bytes: Uint8Array, profile: EngineProfile = standardProfile): Promise<EngineDeploymentRequest> =>
  ({ host, bytes, sourceId: key, expectedSha256: await sha256(bytes), profile, expectedProcessId: key, version: number, limits });
export const check = (host: EngineHost, number: number) => version(host, "Check", number, document("Check", null, `T${String(number)}`));
export const order = (host: EngineHost, number: number, call: Call = { target: "t:Check" }) => version(host, "Order", number, document("Order", call));

/** The processes a registered deployment carries from others, by key, version and deployment. */
export async function carried(host: EngineHost, deploymentId: number) {
  const { program } = (await host.population.registered(deploymentId))!;
  return (program as unknown as { readonly processes: readonly { readonly definition: { readonly key: string; readonly version: number; readonly deployment: number } }[] })
    .processes.map(({ definition: { key, version: number, deployment } }) => [key, number, deployment]);
}

/** `host` where `between` happens after each of the first `times` readings a caller is assembled from, or after those of another `member`. */
export function overtaking(host: EngineHost, times: number, between: (reading: number) => Promise<unknown>,
  member: "newestVersions" | "deployment" = "newestVersions"): EngineHost & { readonly readings: () => number } {
  let readings = 0;
  const { population } = host;
  const after = <Asked, Read>(ask: (asked: Asked) => Promise<Read>) => async (asked: Asked): Promise<Read> => {
    const read = await ask(asked);
    readings += 1;
    if (readings <= times) await between(readings);
    return read;
  };
  const overtakenMember = member === "deployment" ? after(population.deployment.bind(population)) : after(population.newestVersions.bind(population));
  // The hosted population is a class whose methods a spread would drop, and its private fields need the instance itself.
  const overtaken = new Proxy(population, {
    get(target, asked) {
      const value: unknown = Reflect.get(target, asked, target);
      return asked === member ? overtakenMember : typeof value === "function" ? value.bind(target) : value;
    },
  });
  return { ...host, population: overtaken, readings: () => readings };
}
