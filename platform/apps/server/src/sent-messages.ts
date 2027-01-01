import type { InternalFailureReporter } from "@bpmn-lean/platform-contracts";
import type { BpmnEngineGatewayRuntime } from "@bpmn-lean/platform-engine-gateway";
import { OperationsAuthorizationDecision, OperationsAuthorizationSurface } from "@bpmn-lean/platform-identity-policy";
import type { ActorResolver, OperationsAuthorizationPolicy } from "@bpmn-lean/platform-identity-policy";
import { EngineRetention, SentMessageHttpRoutes, SentMessageService } from "@bpmn-lean/platform-operate";
import type { SentMessageRepository } from "@bpmn-lean/platform-operate";

import { ServiceFailureFamily } from "./service-failure-reporter.js";
import type { ServiceFailureReporter } from "./service-failure-reporter.js";

/** The part of a request's time in which the engine has to answer a sent Message, so that its sender is told that nobody knows yet and not nothing. */
const engineShare = 0.8;

/** The routes of sent Messages, the same in both modes but for the store. */
export function createSentMessageRoutes({ repository, engine, actors, authorization, answerLimitMs, reportServiceFailure, reportInternalFailure }: Readonly<{
  repository: SentMessageRepository;
  engine: Pick<BpmnEngineGatewayRuntime, "messages" | "processOperations">;
  actors: ActorResolver;
  authorization: OperationsAuthorizationPolicy;
  answerLimitMs: number;
  reportServiceFailure: ServiceFailureReporter;
  reportInternalFailure: InternalFailureReporter;
}>): SentMessageHttpRoutes {
  return new SentMessageHttpRoutes({
    messages: new SentMessageService({
      repository, actors, sender: engine.messages, retention: new EngineRetention(engine.processOperations),
      mayOperate: (actor) => authorization.decide(actor, OperationsAuthorizationSurface.Messages) === OperationsAuthorizationDecision.Permitted,
      answerWithinMs: answerLimitMs * engineShare,
      reportFailure: (error) => { reportServiceFailure(ServiceFailureFamily.SentMessage, error); },
    }),
    reportInternalFailure,
  });
}
