/**
 * The limits of a population that a document passes by itself or together with what is deployed already. The registration decides
 * them, but only after the version is stored and has its number: so a deployment asks here first, and its author reads the limit
 * and the document's own count.
 */
import { deploymentSummary, type Program } from "@bpmn-lean/kernel";
import {
  deploymentKeysBoundCode, deploymentMessageStartsBoundCode, messageStartNameBoundCode, messageStartSubscribersBoundCode, modelRefusal,
  populationCapacity, processKeyBoundCode, type ModelRefusalCode, type NameRecord,
} from "@bpmn-lean/temporal-host/host";

import type { EngineFailure } from "./common.js";
import type { EngineHost } from "./host.js";

/** How long a deployment waits for the population's word on a Message name; without one the registration alone decides. */
const startersWaitMs = 5_000;

const bytesOf = (text: string): number => new TextEncoder().encode(text).byteLength;

/** The process keys of a document and the names of the Messages its root process begins with, each once. */
function countedOf(decoded: Program): Readonly<{ key: string; keys: readonly string[]; names: readonly string[] }> {
  const { key, keys, messageStartNames } = deploymentSummary(decoded);
  return { key, keys: [...new Set([key, ...keys])], names: [...new Set(messageStartNames)] };
}

/** The refusal of a document that no population takes, for its processes or the Messages its root process begins with. */
export function modelLimitRefusal(decoded: Program): EngineFailure | null {
  const counted = countedOf(decoded);
  const code = modelRefusal(counted);
  return code === null ? null : { code, evidence: limitWords(code, counted) };
}

function limitWords(code: ModelRefusalCode, { key, keys, names }: ReturnType<typeof countedOf>): string {
  const { deploymentKeys, deploymentMessageStarts, processKeyBytes, messageStartNameBytes } = populationCapacity;
  switch (code) {
    case deploymentKeysBoundCode:
      return `The file has ${String(keys.length)} processes. The engine takes at most ${String(deploymentKeys)}. Divide it into several files.`;
    case deploymentMessageStartsBoundCode:
      return `\`${key}\` begins with ${String(names.length)} Messages of different names. The engine takes at most ${String(deploymentMessageStarts)}. ` +
        `Divide it into processes that begin with at most ${String(deploymentMessageStarts)} each and call a process with what they have in common.`;
    // A process identifier is ASCII, so its bytes are its characters.
    case processKeyBoundCode: {
      const long = keys.find((each) => bytesOf(each) > processKeyBytes)!;
      return `The process identifier ${long} has ${String(long.length)} characters. The engine takes at most ${String(processKeyBytes)}.`;
    }
    case messageStartNameBoundCode: {
      const long = names.find((name) => bytesOf(name) > messageStartNameBytes)!;
      return `The Message name ${long}, with which \`${key}\` begins, has ${String(bytesOf(long))} bytes in UTF-8. The engine takes at most ` +
        `${String(messageStartNameBytes)} there. Shorten it; a letter outside the English alphabet takes two bytes or more.`;
    }
  }
}

/**
 * The refusal of a document whose root process would be one too many of those that begin with a Message of the same name. Another
 * deployment can still come between this and the registration, which then keeps the version waiting.
 */
export async function messageStartersRefusal(host: EngineHost, decoded: Program): Promise<EngineFailure | null> {
  const [full] = await fullNames(host, countedOf(decoded));
  return full === undefined ? null : { code: messageStartSubscribersBoundCode,
    evidence: `${startersWords([full])} Give the Message another name, or deploy one of those processes without it first.` };
}

/** What a registration was refused for with `messageStartSubscribersBoundCode`: by every name of the document where the population does not say which. */
export async function messageStartersEvidence(host: EngineHost, decoded: Program): Promise<string> {
  const counted = countedOf(decoded);
  const full = await fullNames(host, counted);
  return startersWords(full.length === 0 ? counted.names : full);
}

/** The names of `counted` with which as many other processes begin already as the engine takes. */
async function fullNames(host: EngineHost, { key, names }: ReturnType<typeof countedOf>): Promise<readonly string[]> {
  if (names.length === 0) return [];
  return (await startersOf(host, names)).filter(({ keys }) => keys.filter((each) => each !== key).length >= populationCapacity.messageStartSubscribers).map(({ name }) => name);
}

function startersWords(names: readonly string[]): string {
  const most = String(populationCapacity.messageStartSubscribers);
  const named = names.map((name) => `\`${name}\``).reduce((words, name) => `${words} or ${name}`);
  return `${most} other processes begin with a Message named ${named}. The engine takes at most ${most}.`;
}

/** `[]` where the population does not say it in time or at all. */
async function startersOf(host: EngineHost, names: readonly string[]): Promise<readonly NameRecord[]> {
  const { promise: late, resolve } = Promise.withResolvers<readonly NameRecord[]>();
  const timer = setTimeout(resolve, startersWaitMs, []);
  try {
    return await Promise.race([host.population.messageStarters(names).catch((): readonly NameRecord[] => []), late]);
  } finally {
    clearTimeout(timer);
  }
}
