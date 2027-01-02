import type { InternalFailureReporter } from "@bpmn-lean/platform-contracts";
import type { BpmnEngineGatewayRuntime } from "@bpmn-lean/platform-engine-gateway";
import { OperationsAuthorizationDecision, OperationsAuthorizationSurface } from "@bpmn-lean/platform-identity-policy";
import type { ActorContext, ActorResolver, OperationsAuthorizationPolicy } from "@bpmn-lean/platform-identity-policy";
import { EngineRetention, SentMessageHttpRoutes, SentMessageService, SentSignalHttpRoutes, SentSignalService } from "@bpmn-lean/platform-operate";
import type { SentMessageRepository, SentSignalRepository } from "@bpmn-lean/platform-operate";

import { engineShare } from "./request-time.js";
import { ServiceFailureFamily } from "./service-failure-reporter.js";
import type { ServiceFailureReporter } from "./service-failure-reporter.js";


/** The routes of sent Messages and Signals, the same in both modes but for the stores. */
export function createSentCommandRoutes({ messages, signals, engine, actors, authorization, answerLimitMs, reportServiceFailure, reportInternalFailure }: Readonly<{
  messages: SentMessageRepository;
  signals: SentSignalRepository;
  engine: Pick<BpmnEngineGatewayRuntime, "messages" | "signals" | "processOperations">;
  actors: ActorResolver;
  authorization: OperationsAuthorizationPolicy;
  answerLimitMs: number;
  reportServiceFailure: ServiceFailureReporter;
  reportInternalFailure: InternalFailureReporter;
}>): Readonly<{ handle(request: Request): Promise<Response | null> }> {
  const shared = (surface: OperationsAuthorizationSurface, family: ServiceFailureFamily) => ({
    actors, retention: new EngineRetention(engine.processOperations), answerWithinMs: answerLimitMs * engineShare,
    mayOperate: (actor: ActorContext) => authorization.decide(actor, surface) === OperationsAuthorizationDecision.Permitted,
    reportFailure: (error: unknown) => { reportServiceFailure(family, error); },
  });
  const messageRoutes = new SentMessageHttpRoutes({
    messages: new SentMessageService({ ...shared(OperationsAuthorizationSurface.Messages, ServiceFailureFamily.SentMessage), repository: messages, sender: engine.messages }), reportInternalFailure,
  });
  const signalRoutes = new SentSignalHttpRoutes({
    signals: new SentSignalService({ ...shared(OperationsAuthorizationSurface.Signals, ServiceFailureFamily.SentSignal), repository: signals, sender: engine.signals }), reportInternalFailure,
  });
  return { handle: async (request) => await messageRoutes.handle(request) ?? await signalRoutes.handle(request) };
}
