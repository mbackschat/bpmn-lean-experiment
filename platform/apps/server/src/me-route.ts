import { PublicApiErrorCode, mePath } from "@bpmn-lean/platform-contracts";
import type { PublicMe, PublicSignIn } from "@bpmn-lean/platform-contracts";
import { OperationsAuthorizationDecision, OperationsAuthorizationSurface } from "@bpmn-lean/platform-identity-policy";
import type { ActorResolver, OperationsAuthorizationPolicy } from "@bpmn-lean/platform-identity-policy";

import { errorResponse } from "./error-response.js";
import type { PlatformHttpRoute } from "./http-adapter.js";

export type MeRouteOptions = Readonly<{
  actors: ActorResolver;
  authorization: Pick<OperationsAuthorizationPolicy, "decide">;
  signIn: PublicSignIn;
}>;

/** Tells whoever asks as whom the server takes them. */
export function createMeRoute({ actors, authorization, signIn }: MeRouteOptions): PlatformHttpRoute {
  return async (request) => {
    const { pathname, search } = new URL(request.url);
    if (pathname !== mePath()) return null;
    if (request.method !== "GET") {
      const refused = errorResponse(405, PublicApiErrorCode.MethodNotAllowed, "The HTTP method is not allowed for the signed-in person.");
      refused.headers.set("allow", "GET");
      return refused;
    }
    if (search !== "") return errorResponse(400, PublicApiErrorCode.InvalidRequest, "The request for the signed-in person has no parameters.");
    const actor = actors.resolveActor();
    const me: PublicMe = {
      person: actor.id,
      // The bytes of UTF-8 have the order of Unicode scalars, which UTF-16 has not.
      groups: actor.groups.toSorted((left, right) => Buffer.compare(Buffer.from(left), Buffer.from(right))),
      isOperator: authorization.decide(actor, OperationsAuthorizationSurface.IncidentList) === OperationsAuthorizationDecision.Permitted,
      signIn,
    };
    return Response.json(me);
  };
}
