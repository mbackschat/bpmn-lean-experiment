import { decodeExecutionPublicationExport } from "./execution-publication-decoders.js";
import type { PublicationIdentity } from "./publication-identity.js";
import { serializeCanonicalJsonValue } from "./canonical-json.js";

/** Canonicalizes one already decoded publication value for stable overlap comparison. */
export function serializeCanonicalExecutionPublicationValue(
  value: unknown,
): Uint8Array {
  return serializeCanonicalJsonValue(value);
}

/** Validates and emits the selected exact UTF-8 execution export representation. */
export function serializeExecutionPublicationExport(
  value: unknown,
  identity: PublicationIdentity,
): Uint8Array {
  const publication = decodeExecutionPublicationExport(value, identity);
  return serializeCanonicalExecutionPublicationValue(publication);
}
