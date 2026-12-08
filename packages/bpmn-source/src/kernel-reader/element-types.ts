/**
 * Every concrete BPMN 2.0.2 element type, as the reader names an element's type (`$type`): the one list the inert
 * table's `readOn` lists draw from, which `kernel-reader-element-types.test.ts` holds equal to the concrete types of the
 * parser descriptor (`bpmn-2.0.2-moddle-descriptor.ts`).
 */
export const bpmnElementTypes = [
  "bpmn:AdHocSubProcess", "bpmn:Assignment", "bpmn:Association", "bpmn:Auditing", "bpmn:BoundaryEvent",
  "bpmn:BusinessRuleTask", "bpmn:CallActivity", "bpmn:CallChoreography", "bpmn:CallConversation",
  "bpmn:CancelEventDefinition", "bpmn:Category", "bpmn:CategoryValue", "bpmn:Choreography", "bpmn:ChoreographyTask",
  "bpmn:Collaboration", "bpmn:CompensateEventDefinition", "bpmn:ComplexBehaviorDefinition", "bpmn:ComplexGateway",
  "bpmn:ConditionalEventDefinition", "bpmn:Conversation", "bpmn:ConversationAssociation", "bpmn:ConversationLink",
  "bpmn:CorrelationKey", "bpmn:CorrelationProperty", "bpmn:CorrelationPropertyBinding",
  "bpmn:CorrelationPropertyRetrievalExpression", "bpmn:CorrelationSubscription", "bpmn:DataAssociation",
  "bpmn:DataInput", "bpmn:DataInputAssociation", "bpmn:DataObject", "bpmn:DataObjectReference", "bpmn:DataOutput",
  "bpmn:DataOutputAssociation", "bpmn:DataState", "bpmn:DataStore", "bpmn:DataStoreReference", "bpmn:Definitions",
  "bpmn:Documentation", "bpmn:EndEvent", "bpmn:EndPoint", "bpmn:Error", "bpmn:ErrorEventDefinition",
  "bpmn:Escalation", "bpmn:EscalationEventDefinition", "bpmn:EventBasedGateway", "bpmn:ExclusiveGateway",
  "bpmn:Expression", "bpmn:Extension", "bpmn:ExtensionAttributeDefinition", "bpmn:ExtensionDefinition",
  "bpmn:ExtensionElements", "bpmn:FormalExpression", "bpmn:GlobalBusinessRuleTask", "bpmn:GlobalChoreographyTask",
  "bpmn:GlobalConversation", "bpmn:GlobalManualTask", "bpmn:GlobalScriptTask", "bpmn:GlobalTask",
  "bpmn:GlobalUserTask", "bpmn:Group", "bpmn:HumanPerformer", "bpmn:ImplicitThrowEvent", "bpmn:Import",
  "bpmn:InclusiveGateway", "bpmn:InputOutputBinding", "bpmn:InputOutputSpecification", "bpmn:InputSet",
  "bpmn:Interface", "bpmn:IntermediateCatchEvent", "bpmn:IntermediateThrowEvent", "bpmn:ItemAwareElement",
  "bpmn:ItemDefinition", "bpmn:Lane", "bpmn:LaneSet", "bpmn:LinkEventDefinition", "bpmn:ManualTask", "bpmn:Message",
  "bpmn:MessageEventDefinition", "bpmn:MessageFlow", "bpmn:MessageFlowAssociation", "bpmn:Monitoring",
  "bpmn:MultiInstanceLoopCharacteristics", "bpmn:Operation", "bpmn:OutputSet", "bpmn:ParallelGateway",
  "bpmn:Participant", "bpmn:ParticipantAssociation", "bpmn:ParticipantMultiplicity", "bpmn:PartnerEntity",
  "bpmn:PartnerRole", "bpmn:Performer", "bpmn:PotentialOwner", "bpmn:Process", "bpmn:Property", "bpmn:ReceiveTask",
  "bpmn:Relationship", "bpmn:Rendering", "bpmn:Resource", "bpmn:ResourceAssignmentExpression",
  "bpmn:ResourceParameter", "bpmn:ResourceParameterBinding", "bpmn:ResourceRole", "bpmn:ScriptTask", "bpmn:SendTask",
  "bpmn:SequenceFlow", "bpmn:ServiceTask", "bpmn:Signal", "bpmn:SignalEventDefinition",
  "bpmn:StandardLoopCharacteristics", "bpmn:StartEvent", "bpmn:SubChoreography", "bpmn:SubConversation",
  "bpmn:SubProcess", "bpmn:Task", "bpmn:TerminateEventDefinition", "bpmn:TextAnnotation", "bpmn:TimerEventDefinition",
  "bpmn:Transaction", "bpmn:UserTask",
] as const;

/** A concrete BPMN 2.0.2 element type. */
export type BpmnElementType = (typeof bpmnElementTypes)[number];
