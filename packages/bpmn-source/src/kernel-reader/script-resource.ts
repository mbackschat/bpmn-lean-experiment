import { ReadRefusal, ReadRefusalCode } from "./model.js";
import { sha256Of } from "./source.js";
import type { KernelSource } from "./source.js";
import type { KernelJson } from "./wire.js";

/**
 * The prefix under which CIB loads a script's text from its deployment (`ResourceUtil.loadResourceContent`,
 * `ResourceUtil.java:43-81`): it splits a resource name at its first `://`, reads `deployment` from the deployment's
 * resource of the rest's name and any other name, an unprefixed one included, from the engine's class path.
 */
const deploymentPrefix = "deployment://";

/**
 * The deployment's resources the program's scripts name, in name order (`Program.scriptResources`): each name a script
 * site read under `deployment://`, bound to the deployed resource of that name by its exact bytes and read as UTF-8,
 * as CIB decodes it. A name no resource carries binds nothing, since CIB deploys it and fails only when it runs; bytes
 * that do not match their digest, two resources of one name, or bytes that are not UTF-8 (which Java's decoder would
 * replace) are refused rather than guessed.
 */
export async function readScriptResources(source: KernelSource, names: ReadonlySet<string>): Promise<KernelJson[]> {
  const located = [...names].filter((name) => name.startsWith(deploymentPrefix)).map((name) => name.slice(deploymentPrefix.length));
  const resources: KernelJson[] = [];
  for (const name of [...new Set(located)].sort()) {
    const matching = (source.resources ?? []).filter((resource) => resource.name === name);
    if (matching.length > 1) throw new ReadRefusal(ReadRefusalCode.SourceIdentityMismatch, null, `${matching.length} resources named ${name}`);
    const [resource] = matching;
    if (resource === undefined) continue;
    if (resource.bytes.byteLength > source.limits.maxBytes) {
      throw new ReadRefusal(ReadRefusalCode.SourceTooLarge, null, `${name}: ${resource.bytes.byteLength} bytes`);
    }
    const sha256 = await sha256Of(resource.bytes);
    if (sha256 !== resource.sha256) throw new ReadRefusal(ReadRefusalCode.SourceIdentityMismatch, null, `${name}: captured ${sha256}`);
    let text: string;
    try {
      // Java's `new String(bytes, UTF-8)` keeps a byte-order mark as U+FEFF, so the decoder must not strip it.
      text = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(resource.bytes);
    } catch {
      throw new ReadRefusal(ReadRefusalCode.SourceEncoding, null, `${name} is not valid UTF-8`);
    }
    resources.push({ name, sourceSha256: sha256, text });
  }
  return resources;
}
